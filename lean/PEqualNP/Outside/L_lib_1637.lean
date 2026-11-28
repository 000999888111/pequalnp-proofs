import PEqualNP.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace PEqualNP.Outside.L_lib_1637_aux

open scoped BigOperators

def digit (m j : Nat) : Nat :=
  m / (2 ^ (j + 1)) * 2 ^ j + (m % (2 ^ (j + 1)) - 2 ^ j)

def digitS (m j : Nat) : Nat :=
  (Finset.range m).sum (fun t => if t.testBit j then 1 else 0)

def distMul (m P : Nat) : Nat :=
  min (m % P) (P - m % P)

def bitCount (t : Nat) : Nat :=
  (Finset.range t).sum (fun j => if t.testBit j then 1 else 0)

def hartE (m : Nat) : Nat :=
  (Finset.range m).sum bitCount

def cap {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat) (h : Fin f)
    (T : Finset (Fin n)) : Nat :=
  (Finset.range ((T ∩ axes h).card)).sum (digit (M h))

def Kval {f : Nat} (M : Fin f → Nat) : Nat :=
  1 + ∑ h : Fin f, M h

def allowedD {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (b : Finset (Fin n) → Fin (Kval M)) : Prop :=
  (∑ x : Finset (Fin n), (b x).val) = M h ∧
    ∀ x : Finset (Fin n), ¬ x ⊆ axes h → (b x).val = 0

def flipsD {n f : Nat} {M : Fin f → Nat}
    (b : Finset (Fin n) → Fin (Kval M)) (i : Fin n) : Nat :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).sum
    (fun x => min (b x).val (b (insert i x)).val)

lemma testBit_iff_mod (t j : Nat) :
    t.testBit j = true ↔ 2 ^ j ≤ t % 2 ^ (j + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  have hH : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hP : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hmod : t % 2 ^ (j + 1) < 2 * 2 ^ j := by
    rw [← hP]
    exact Nat.mod_lt t (Nat.pow_pos (by decide))
  have hdiv : t / 2 ^ j = t / 2 ^ (j + 1) * 2 + (t % 2 ^ (j + 1)) / 2 ^ j := by
    have h1 : t = 2 ^ j * (t / 2 ^ (j + 1) * 2) + t % 2 ^ (j + 1) := by
      calc
        t = 2 ^ (j + 1) * (t / 2 ^ (j + 1)) + t % 2 ^ (j + 1) := (Nat.div_add_mod t _).symm
        _ = 2 ^ j * (t / 2 ^ (j + 1) * 2) + t % 2 ^ (j + 1) := by rw [hP]; ring
    conv_lhs => rw [h1]
    rw [Nat.mul_add_div hH]
  rw [hdiv]
  have hmod2 : (t / 2 ^ (j + 1) * 2 + t % 2 ^ (j + 1) / 2 ^ j) % 2 =
      (t % 2 ^ (j + 1) / 2 ^ j) % 2 := by
    omega
  rw [hmod2]
  by_cases hlt : t % 2 ^ (j + 1) < 2 ^ j
  · have hq : t % 2 ^ (j + 1) / 2 ^ j = 0 := Nat.div_eq_of_lt hlt
    rw [hq]
    omega
  · have hq : t % 2 ^ (j + 1) / 2 ^ j = 1 := by
      apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      · exact (Nat.le_div_iff_mul_le hH).mpr (by omega)
    rw [hq]
    omega

lemma digit_zero (j : Nat) : digit 0 j = 0 := by
  simp [digit]

lemma digit_eq_digitS (m j : Nat) : digit m j = digitS m j := by
  induction m with
  | zero =>
    simp [digit, digitS]
  | succ m ih =>
    rw [digitS, Finset.sum_range_succ, ← digitS, ← ih]
    unfold digit
    have hH : 0 < 2 ^ j := Nat.pow_pos (by decide)
    have hP : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have hPpos : 0 < 2 ^ (j + 1) := Nat.pow_pos (by decide)
    have hrm : m % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt m hPpos
    have htb := testBit_iff_mod m j
    by_cases hwrap : m % 2 ^ (j + 1) + 1 = 2 ^ (j + 1)
    · have h1 : m + 1 = 2 ^ (j + 1) * (m / 2 ^ (j + 1) + 1) := by
        have hdm := Nat.div_add_mod m (2 ^ (j + 1))
        have hexp : 2 ^ (j + 1) * (m / 2 ^ (j + 1) + 1) =
            2 ^ (j + 1) * (m / 2 ^ (j + 1)) + 2 ^ (j + 1) := by ring
        omega
      have hdiv : (m + 1) / 2 ^ (j + 1) = m / 2 ^ (j + 1) + 1 := by
        rw [h1, Nat.mul_div_cancel_left _ hPpos]
      have hmod : (m + 1) % 2 ^ (j + 1) = 0 := by
        rw [h1, Nat.mul_mod_right]
      have hbit : m.testBit j = true := htb.mpr (by omega)
      rw [hdiv, hmod, hbit]
      simp only [ite_true]
      have hmul : (m / 2 ^ (j + 1) + 1) * 2 ^ j = m / 2 ^ (j + 1) * 2 ^ j + 2 ^ j := by ring
      omega
    · have hlt : m % 2 ^ (j + 1) + 1 < 2 ^ (j + 1) := by omega
      have hdiv : (m + 1) / 2 ^ (j + 1) = m / 2 ^ (j + 1) := by
        have h1 : m + 1 = 2 ^ (j + 1) * (m / 2 ^ (j + 1)) + (m % 2 ^ (j + 1) + 1) := by
          have := Nat.div_add_mod m (2 ^ (j + 1))
          omega
        rw [h1, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
      have hmod : (m + 1) % 2 ^ (j + 1) = m % 2 ^ (j + 1) + 1 := by
        have h1 : m + 1 = 2 ^ (j + 1) * (m / 2 ^ (j + 1)) + (m % 2 ^ (j + 1) + 1) := by
          have := Nat.div_add_mod m (2 ^ (j + 1))
          omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod]
      by_cases hge : 2 ^ j ≤ m % 2 ^ (j + 1)
      · have hbit : m.testBit j = true := htb.mpr hge
        rw [hbit]
        simp only [ite_true]
        omega
      · have hbit : m.testBit j = false := by
          cases hb : m.testBit j with
          | false => rfl
          | true => exact False.elim (hge (htb.mp hb))
        rw [hbit]
        simp only [Bool.false_eq_true, ite_false]
        omega

lemma two_mul_digit_add_distMul (m j : Nat) :
    2 * digit m j + distMul m (2 ^ (j + 1)) = m := by
  unfold digit distMul
  have hP : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv : 2 ^ (j + 1) * (m / 2 ^ (j + 1)) + m % 2 ^ (j + 1) = m :=
    Nat.div_add_mod m (2 ^ (j + 1))
  have hmul : 2 * (m / 2 ^ (j + 1) * 2 ^ j) = 2 ^ (j + 1) * (m / 2 ^ (j + 1)) := by
    rw [hP]
    ring
  omega

lemma distMul_double (m P : Nat) (hP : 0 < P) :
    distMul m P ≤ distMul m (2 * P) := by
  unfold distMul
  have h2P : 0 < 2 * P := by omega
  have hr : m % (2 * P) < 2 * P := Nat.mod_lt m h2P
  have hmod : m % P = (m % (2 * P)) % P := by
    have h1 : m = (2 * P) * (m / (2 * P)) + m % (2 * P) := (Nat.div_add_mod m (2 * P)).symm
    conv_lhs => rw [h1]
    have h2 : 2 * P * (m / (2 * P)) = P * (2 * (m / (2 * P))) := by ring
    rw [h2, Nat.mul_add_mod]
  rw [hmod]
  by_cases hlt : m % (2 * P) < P
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hsub : m % (2 * P) % P = m % (2 * P) - P := by
      have h1 : m % (2 * P) = P * 1 + (m % (2 * P) - P) := by omega
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    omega

lemma digit_antitone_step (m j : Nat) : digit m (j + 1) ≤ digit m j := by
  have h1 := two_mul_digit_add_distMul m j
  have h2 := two_mul_digit_add_distMul m (j + 1)
  have h3 : distMul m (2 ^ (j + 1)) ≤ distMul m (2 ^ (j + 1 + 1)) := by
    have hpow : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    exact distMul_double m (2 ^ (j + 1)) (Nat.pow_pos (by decide))
  omega

lemma digit_antitone {m a b : Nat} (h : a ≤ b) : digit m b ≤ digit m a := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (digit_antitone_step m _) ih

lemma distMul_add (m1 m2 P : Nat) (hP : 0 < P) :
    distMul (m1 + m2) P ≤ distMul m1 P + distMul m2 P := by
  unfold distMul
  have hr1 : m1 % P < P := Nat.mod_lt m1 hP
  have hr2 : m2 % P < P := Nat.mod_lt m2 hP
  have hmod : (m1 + m2) % P = (m1 % P + m2 % P) % P := Nat.add_mod m1 m2 P
  rw [hmod]
  by_cases hlt : m1 % P + m2 % P < P
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hsub : (m1 % P + m2 % P) % P = m1 % P + m2 % P - P := by
      have h1 : m1 % P + m2 % P = P * 1 + (m1 % P + m2 % P - P) := by omega
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    omega

lemma digit_superadd (m1 m2 j : Nat) :
    digit m1 j + digit m2 j ≤ digit (m1 + m2) j := by
  have h1 := two_mul_digit_add_distMul m1 j
  have h2 := two_mul_digit_add_distMul m2 j
  have h3 := two_mul_digit_add_distMul (m1 + m2) j
  have h4 := distMul_add m1 m2 (2 ^ (j + 1)) (Nat.pow_pos (by decide))
  omega

lemma multiset_sum_digit_le (ms : Multiset Nat) (j : Nat) :
    (ms.map (fun m => digit m j)).sum ≤ digit ms.sum j := by
  induction ms using Multiset.induction with
  | empty => simp [digit_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (digit_superadd a s.sum j)

lemma sum_digit_le_digit_sum {ι : Type*} (s : Finset ι) (w : ι → Nat) (j : Nat) :
    s.sum (fun x => digit (w x) j) ≤ digit (s.sum w) j := by
  simpa [Finset.sum_val, Multiset.map_map] using multiset_sum_digit_le (s.val.map w) j

lemma testBit_false_of_lt_two_pow {t j : Nat} (h : t < 2 ^ j) :
    t.testBit j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  rfl

lemma bitCount_eq_range (t d : Nat) (h : t < 2 ^ d) :
    bitCount t = (Finset.range d).sum (fun j => if t.testBit j then 1 else 0) := by
  unfold bitCount
  have hsub1 : (Finset.range t).sum (fun j => if t.testBit j then 1 else 0) =
      (Finset.range (max t d)).sum (fun j => if t.testBit j then 1 else 0) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.le_max_left t d))
    intro j _ hnot
    have hge : t ≤ j := by
      simp only [Finset.mem_range, not_lt] at hnot
      exact hnot
    have hlt : t < 2 ^ j := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hge)
    rw [testBit_false_of_lt_two_pow hlt]
    rfl
  have hsub2 : (Finset.range d).sum (fun j => if t.testBit j then 1 else 0) =
      (Finset.range (max t d)).sum (fun j => if t.testBit j then 1 else 0) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.le_max_right t d))
    intro j _ hnot
    have hge : d ≤ j := by
      simp only [Finset.mem_range, not_lt] at hnot
      exact hnot
    have hlt : t < 2 ^ j := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hge)
    rw [testBit_false_of_lt_two_pow hlt]
    rfl
  rw [hsub1, hsub2]

lemma testBit_two_mul_zero (k : Nat) : (2 * k).testBit 0 = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp

lemma testBit_two_mul_succ (k j : Nat) : (2 * k).testBit (j + 1) = k.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.mul_div_mul_left k (2 ^ j) (by decide)]

lemma testBit_two_mul_add_one_zero (k : Nat) : (2 * k + 1).testBit 0 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp

lemma testBit_two_mul_add_one_succ (k j : Nat) :
    (2 * k + 1).testBit (j + 1) = k.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv : (2 * k + 1) / (2 * 2 ^ j) = k / 2 ^ j := by
    rw [← Nat.div_div_eq_div_mul]
    have h1 : (2 * k + 1) / 2 = k := by omega
    rw [h1]
  rw [hpow, hdiv]

lemma bitCount_two_mul (k : Nat) : bitCount (2 * k) = bitCount k := by
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have h2k : 2 * k < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  rw [bitCount_eq_range (2 * k) (k + 1) h2k, Finset.sum_range_succ']
  simp only [testBit_two_mul_zero, Bool.false_eq_true, ite_false, Nat.add_zero,
    testBit_two_mul_succ]
  exact (bitCount_eq_range k k hk).symm

lemma bitCount_two_mul_add_one (k : Nat) : bitCount (2 * k + 1) = bitCount k + 1 := by
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have h2k : 2 * k + 1 < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  rw [bitCount_eq_range (2 * k + 1) (k + 1) h2k, Finset.sum_range_succ']
  simp only [testBit_two_mul_add_one_zero, ite_true, testBit_two_mul_add_one_succ]
  rw [← bitCount_eq_range k k hk]

lemma hartE_zero : hartE 0 = 0 := by
  simp [hartE]

lemma hartE_two_mul (k : Nat) : hartE (2 * k) = 2 * hartE k + k := by
  induction k with
  | zero => simp [hartE]
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h1, hartE, Finset.sum_range_succ, Finset.sum_range_succ, ← hartE, ih,
      bitCount_two_mul, bitCount_two_mul_add_one]
    have h2 : hartE (k + 1) = hartE k + bitCount k := by
      rw [hartE, Finset.sum_range_succ, ← hartE]
    omega

lemma hartE_two_mul_add_one (k : Nat) :
    hartE (2 * k + 1) = hartE k + hartE (k + 1) + k := by
  rw [hartE, Finset.sum_range_succ, ← hartE, hartE_two_mul, bitCount_two_mul]
  have h2 : hartE (k + 1) = hartE k + bitCount k := by
    rw [hartE, Finset.sum_range_succ, ← hartE]
  omega

lemma hart_ineq : ∀ s m0 m1 : Nat, m0 + m1 = s →
    hartE m0 + hartE m1 + min m0 m1 ≤ hartE (m0 + m1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m0 m1 hsum
    by_cases h0 : m0 = 0
    · subst h0
      simp [hartE_zero]
    by_cases h1 : m1 = 0
    · subst h1
      simp [hartE_zero]
    set a := m0 / 2
    set b := m1 / 2
    have hm0 : m0 = 2 * a + m0 % 2 := (Nat.div_add_mod m0 2).symm
    have hm1 : m1 = 2 * b + m1 % 2 := (Nat.div_add_mod m1 2).symm
    have hr0 : m0 % 2 = 0 ∨ m0 % 2 = 1 := by omega
    have hr1 : m1 % 2 = 0 ∨ m1 % 2 = 1 := by omega
    rcases hr0 with h0r | h0r <;> rcases hr1 with h1r | h1r
    · have e0 : m0 = 2 * a := by omega
      have e1 : m1 = 2 * b := by omega
      rw [e0, e1]
      have es : 2 * a + 2 * b = 2 * (a + b) := by omega
      rw [es, hartE_two_mul, hartE_two_mul, hartE_two_mul]
      have hrec := ih (a + b) (by omega) a b rfl
      omega
    · have e0 : m0 = 2 * a := by omega
      have e1 : m1 = 2 * b + 1 := by omega
      rw [e0, e1]
      have es : 2 * a + (2 * b + 1) = 2 * (a + b) + 1 := by omega
      rw [es, hartE_two_mul, hartE_two_mul_add_one, hartE_two_mul_add_one]
      have ha : 0 < a := by omega
      have hrec1 := ih (a + b) (by omega) a b rfl
      have hrec2 := ih (a + (b + 1)) (by omega) a (b + 1) rfl
      have hadd : a + (b + 1) = a + b + 1 := by omega
      rw [hadd] at hrec2
      omega
    · have e0 : m0 = 2 * a + 1 := by omega
      have e1 : m1 = 2 * b := by omega
      rw [e0, e1]
      have es : 2 * a + 1 + 2 * b = 2 * (a + b) + 1 := by omega
      rw [es, hartE_two_mul_add_one, hartE_two_mul, hartE_two_mul_add_one]
      have hb : 0 < b := by omega
      have hrec1 := ih (a + b) (by omega) a b rfl
      have hrec2 := ih ((a + 1) + b) (by omega) (a + 1) b rfl
      have hadd : a + 1 + b = a + b + 1 := by omega
      rw [hadd] at hrec2
      omega
    · have e0 : m0 = 2 * a + 1 := by omega
      have e1 : m1 = 2 * b + 1 := by omega
      rw [e0, e1]
      have es : 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) := by omega
      rw [es, hartE_two_mul_add_one, hartE_two_mul_add_one, hartE_two_mul]
      have hrec1 := ih (a + (b + 1)) (by omega) a (b + 1) rfl
      have hrec2 := ih ((a + 1) + b) (by omega) (a + 1) b rfl
      have hadd1 : a + (b + 1) = a + b + 1 := by omega
      have hadd2 : a + 1 + b = a + b + 1 := by omega
      rw [hadd1] at hrec1
      rw [hadd2] at hrec2
      omega

lemma hartE_eq_sum_digit (m d : Nat) (h : m ≤ 2 ^ d) :
    hartE m = (Finset.range d).sum (digit m) := by
  unfold hartE
  have h1 : (Finset.range m).sum bitCount =
      (Finset.range m).sum (fun t => (Finset.range d).sum (fun j => if t.testBit j then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_range] at ht
    exact bitCount_eq_range t d (Nat.lt_of_lt_of_le ht h)
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact (digit_eq_digitS m j).symm

lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter (fun x => ¬ p x)).card + (s.filter p).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2

def edgeCount {n : Nat} (S : Finset (Finset (Fin n))) (i : Fin n) : Nat :=
  (S.filter (fun z => i ∉ z ∧ insert i z ∈ S)).card

def cubeEdges {n : Nat} (A : Finset (Fin n)) (S : Finset (Finset (Fin n))) : Nat :=
  A.sum (edgeCount S)

lemma hypercube_edge_bound {n : Nat} (A : Finset (Fin n)) :
    ∀ S : Finset (Finset (Fin n)), (∀ z ∈ S, z ⊆ A) → cubeEdges A S ≤ hartE S.card := by
  induction A using Finset.induction with
  | empty =>
    intro S _
    simp [cubeEdges]
  | insert a A' ha ih =>
    intro S hS
    set S0 := S.filter (fun z => a ∉ z)
    set S1raw := S.filter (fun z => a ∈ z)
    set S1 := S1raw.image (fun z => z.erase a)
    have hS0_sub : ∀ z ∈ S0, z ⊆ A' := by
      intro z hz
      simp only [S0, Finset.mem_filter] at hz
      intro x hx
      have hmem := hS z hz.1 hx
      simp only [Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact False.elim (hz.2 hx)
      · exact hmem
    have hS1_sub : ∀ z ∈ S1, z ⊆ A' := by
      intro z hz
      simp only [S1, S1raw, Finset.mem_image, Finset.mem_filter] at hz
      rcases hz with ⟨y, ⟨hyS, _⟩, rfl⟩
      intro x hx
      simp only [Finset.mem_erase] at hx
      have hmem := hS y hyS hx.2
      simp only [Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact False.elim (hx.1 rfl)
      · exact hmem
    have hS1_card : S1.card = S1raw.card := by
      apply Finset.card_image_of_injOn
      intro y1 hy1 y2 hy2 heq
      simp only [S1raw, Finset.mem_coe, Finset.mem_filter] at hy1 hy2
      dsimp only at heq
      have h1 : insert a (y1.erase a) = y1 := Finset.insert_erase hy1.2
      have h2 : insert a (y2.erase a) = y2 := Finset.insert_erase hy2.2
      rw [← h1, ← h2, heq]
    have hcard_sum : S0.card + S1.card = S.card := by
      rw [hS1_card]
      exact card_filter_add_not S (fun z => a ∈ z)
    have ha_edge : (S.filter (fun z => a ∉ z ∧ insert a z ∈ S)).card = (S0 ∩ S1).card := by
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_inter, S0, S1, S1raw, Finset.mem_image]
      constructor
      · rintro ⟨hzS, hna, hins⟩
        refine ⟨⟨hzS, hna⟩, insert a z, ⟨hins, Finset.mem_insert_self a z⟩, ?_⟩
        exact Finset.erase_insert hna
      · rintro ⟨⟨hzS, hna⟩, y, ⟨hyS, hay⟩, rfl⟩
        refine ⟨hzS, hna, ?_⟩
        rw [Finset.insert_erase hay]
        exact hyS
    have ha_le : (S0 ∩ S1).card ≤ min S0.card S1.card := by
      exact le_min (Finset.card_le_card Finset.inter_subset_left)
        (Finset.card_le_card Finset.inter_subset_right)
    have hother : ∀ i ∈ A',
        (S.filter (fun z => i ∉ z ∧ insert i z ∈ S)).card =
          (S0.filter (fun z => i ∉ z ∧ insert i z ∈ S0)).card +
          (S1.filter (fun z => i ∉ z ∧ insert i z ∈ S1)).card := by
      intro i hi
      have hia : i ≠ a := fun heq => ha (heq ▸ hi)
      set E := S.filter (fun z => i ∉ z ∧ insert i z ∈ S)
      have hsplit : E.card =
          (E.filter (fun z => a ∉ z)).card + (E.filter (fun z => a ∈ z)).card :=
        (card_filter_add_not E (fun z => a ∈ z)).symm
      rw [hsplit]
      congr 1
      · congr 1
        ext z
        simp only [E, S0, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hzS, hni, hins⟩, hna⟩
          refine ⟨⟨hzS, hna⟩, hni, hins, ?_⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨hia.symm, hna⟩
        · rintro ⟨⟨hzS, hna⟩, hni, hins, _⟩
          exact ⟨⟨hzS, hni, hins⟩, hna⟩
      · apply Finset.card_bij (fun z _ => z.erase a)
        · intro z hz
          simp only [E, S1, S1raw, Finset.mem_filter, Finset.mem_image] at hz ⊢
          rcases hz with ⟨⟨hzS, hni, hins⟩, haz⟩
          refine ⟨⟨z, ⟨hzS, haz⟩, rfl⟩, ?_, ?_⟩
          · intro hmem
            exact hni (Finset.mem_of_mem_erase hmem)
          · refine ⟨insert i z, ⟨hins, Finset.mem_insert_of_mem haz⟩, ?_⟩
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert]
            by_cases hxa : x = a
            · subst hxa
              simp [hia.symm]
            · simp [hxa]
        · intro z1 hz1 z2 hz2 heq
          simp only [E, Finset.mem_filter] at hz1 hz2
          have h1 := Finset.insert_erase hz1.2
          have h2 := Finset.insert_erase hz2.2
          rw [← h1, ← h2, heq]
        · intro w hw
          simp only [S1, S1raw, Finset.mem_filter, Finset.mem_image] at hw
          rcases hw with ⟨⟨y, ⟨hyS, hay⟩, rfl⟩, hni, ⟨y2, ⟨hy2S, hay2⟩, hy2eq⟩⟩
          have hniy : i ∉ y := by
            intro hiy
            exact hni (Finset.mem_erase.mpr ⟨hia, hiy⟩)
          have hins_eq : insert i y = y2 := by
            have h1 : insert a (insert i (y.erase a)) = insert i y := by
              rw [Finset.insert_comm, Finset.insert_erase hay]
            have h2 : insert a (y2.erase a) = y2 := Finset.insert_erase hay2
            rw [← h1, ← hy2eq, h2]
          refine ⟨y, ?_, rfl⟩
          simp only [E, Finset.mem_filter]
          exact ⟨⟨hyS, hniy, hins_eq ▸ hy2S⟩, hay⟩
    rw [cubeEdges, Finset.sum_insert ha]
    change (S.filter (fun z => a ∉ z ∧ insert a z ∈ S)).card +
        A'.sum (fun i => (S.filter (fun z => i ∉ z ∧ insert i z ∈ S)).card) ≤ hartE S.card
    rw [ha_edge]
    have hsum_other : A'.sum (fun i => (S.filter (fun z => i ∉ z ∧ insert i z ∈ S)).card) =
        cubeEdges A' S0 + cubeEdges A' S1 := by
      rw [cubeEdges, cubeEdges, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hother
    rw [hsum_other]
    have ih0 := ih S0 hS0_sub
    have ih1 := ih S1 hS1_sub
    have hhart := hart_ineq (S0.card + S1.card) S0.card S1.card rfl
    rw [hcard_sum] at hhart
    omega

lemma cubeEdges_le_sum_digit {n : Nat} (A : Finset (Fin n)) (S : Finset (Finset (Fin n)))
    (hS : ∀ z ∈ S, z ⊆ A) :
    cubeEdges A S ≤ (Finset.range A.card).sum (digit S.card) := by
  have hsub : S ⊆ A.powerset := by
    intro z hz
    exact Finset.mem_powerset.mpr (hS z hz)
  have hle : S.card ≤ 2 ^ A.card := by
    calc
      S.card ≤ A.powerset.card := Finset.card_le_card hsub
      _ = 2 ^ A.card := Finset.card_powerset A
  rw [← hartE_eq_sum_digit S.card A.card hle]
  exact hypercube_edge_bound A S hS

lemma card_range_filter_lt (K u : Nat) (hu : u < K) :
    ((Finset.range K).filter (fun ℓ => ℓ < u)).card = u := by
  have heq : (Finset.range K).filter (fun ℓ => ℓ < u) = Finset.range u := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [heq, Finset.card_range]

lemma card_range_filter_lt_and (K u v : Nat) (hu : u < K) (_hv : v < K) :
    ((Finset.range K).filter (fun ℓ => ℓ < u ∧ ℓ < v)).card = min u v := by
  have heq : (Finset.range K).filter (fun ℓ => ℓ < u ∧ ℓ < v) = Finset.range (min u v) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [heq, Finset.card_range]

lemma powerset_split_sum {n : Nat} {A R U : Finset (Fin n)}
    (hdisj : Disjoint A R) (hunion : A ∪ R = U) (g : Finset (Fin n) → Nat) :
    U.powerset.sum g = R.powerset.sum (fun y => A.powerset.sum (fun z => g (z ∪ y))) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun p _ => p.2 ∪ p.1)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    rw [← hunion]
    exact Finset.union_subset_union hp.2 hp.1
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, Finset.mem_powerset] at hp1 hp2
    have hAeq : p1.2 = p2.2 := by
      ext x
      constructor
      · intro hx
        have hmem : x ∈ p2.2 ∪ p2.1 := heq ▸ Finset.mem_union_left p1.1 hx
        rcases Finset.mem_union.mp hmem with h2 | h1
        · exact h2
        · exact False.elim (Finset.disjoint_left.mp hdisj (hp1.2 hx) (hp2.1 h1))
      · intro hx
        have hmem : x ∈ p1.2 ∪ p1.1 := heq.symm ▸ Finset.mem_union_left p2.1 hx
        rcases Finset.mem_union.mp hmem with h2 | h1
        · exact h2
        · exact False.elim (Finset.disjoint_left.mp hdisj (hp2.2 hx) (hp1.1 h1))
    have hReq : p1.1 = p2.1 := by
      ext x
      constructor
      · intro hx
        have hmem : x ∈ p2.2 ∪ p2.1 := heq ▸ Finset.mem_union_right p1.2 hx
        rcases Finset.mem_union.mp hmem with h2 | h1
        · exact False.elim (Finset.disjoint_left.mp hdisj (hp2.2 h2) (hp1.1 hx))
        · exact h1
      · intro hx
        have hmem : x ∈ p1.2 ∪ p1.1 := heq.symm ▸ Finset.mem_union_right p2.2 hx
        rcases Finset.mem_union.mp hmem with h2 | h1
        · exact False.elim (Finset.disjoint_left.mp hdisj (hp1.2 h2) (hp2.1 hx))
        · exact h1
    exact Prod.ext hReq hAeq
  · intro x hx
    simp only [Finset.mem_powerset] at hx
    refine ⟨(x ∩ R, x ∩ A), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · ext u
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu
        have hax : u ∈ A ∪ R := hunion.symm ▸ hx hu
        rcases Finset.mem_union.mp hax with hA | hR
        · exact Or.inl ⟨hu, hA⟩
        · exact Or.inr ⟨hu, hR⟩
  · intro _ _
    rfl

def sliceSet {n f : Nat} {M : Fin f → Nat} (A : Finset (Fin n))
    (b : Finset (Fin n) → Fin (Kval M)) (y : Finset (Fin n)) (ℓ : Nat) :
    Finset (Finset (Fin n)) :=
  A.powerset.filter (fun z => ℓ < (b (z ∪ y)).val)

lemma flips_eq_sum_edges {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (b : Finset (Fin n) → Fin (Kval M)) (hb : allowedD axes M h b)
    (T : Finset (Fin n)) {i : Fin n} (hiA : i ∈ T ∩ axes h) :
    flipsD b i =
      (axes h \ T).powerset.sum (fun y =>
        (Finset.range (Kval M)).sum (fun ℓ =>
          edgeCount (sliceSet (T ∩ axes h) b y ℓ) i)) := by
  set A := T ∩ axes h
  set R := axes h \ T
  have hdisj : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro x hxA hxR
    simp only [A, R, Finset.mem_inter, Finset.mem_sdiff] at hxA hxR
    exact hxR.2 hxA.1
  have hunion : A ∪ R = axes h := by
    ext x
    simp only [A, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h1 : flipsD b i =
      (axes h).powerset.sum (fun x => if i ∉ x then min (b x).val (b (insert i x)).val else 0) := by
    unfold flipsD
    rw [Finset.sum_filter]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hnot
    simp only [Finset.mem_powerset] at hnot
    rw [hb.2 x hnot]
    simp
  rw [h1, powerset_split_sum hdisj hunion]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Finset.mem_powerset] at hy
  have hniy : i ∉ y := fun hmem => Finset.disjoint_left.mp hdisj hiA (hy hmem)
  have hinner : A.powerset.sum (fun z => if i ∉ z ∪ y then min (b (z ∪ y)).val (b (insert i (z ∪ y))).val else 0) =
      A.powerset.sum (fun z => (Finset.range (Kval M)).sum (fun ℓ =>
        if i ∉ z ∧ ℓ < (b (z ∪ y)).val ∧ ℓ < (b (insert i z ∪ y)).val then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro z _
    have hiff : i ∉ z ∪ y ↔ i ∉ z := by
      simp [Finset.mem_union, hniy]
    by_cases hniz : i ∉ z
    · rw [if_pos (hiff.mpr hniz)]
      have hcond : ∀ ℓ, (if i ∉ z ∧ ℓ < (b (z ∪ y)).val ∧ ℓ < (b (insert i z ∪ y)).val then 1 else 0) =
          (if ℓ < (b (z ∪ y)).val ∧ ℓ < (b (insert i z ∪ y)).val then 1 else 0) := by
        intro ℓ
        simp [hniz]
      simp_rw [hcond]
      rw [← Finset.card_filter, ← Finset.insert_union]
      exact (card_range_filter_lt_and (Kval M) (b (z ∪ y)).val (b (insert i z ∪ y)).val
        (b (z ∪ y)).isLt (b (insert i z ∪ y)).isLt).symm
    · rw [if_neg (fun hm => hniz (hiff.mp hm))]
      symm
      apply Finset.sum_eq_zero
      intro ℓ _
      simp [hniz]
  rw [hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ℓ _
  unfold edgeCount
  rw [← Finset.card_filter]
  congr 1
  ext z
  simp only [sliceSet, A, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hzA, hni, hlt1, hlt2⟩
    refine ⟨⟨hzA, hlt1⟩, hni, ?_, hlt2⟩
    exact Finset.insert_subset_iff.mpr ⟨hiA, hzA⟩
  · rintro ⟨⟨hzA, hlt1⟩, hni, _, hlt2⟩
    exact ⟨hzA, hni, hlt1, hlt2⟩

lemma sum_card_sliceSet {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (b : Finset (Fin n) → Fin (Kval M)) (hb : allowedD axes M h b)
    (T : Finset (Fin n)) :
    (axes h \ T).powerset.sum (fun y =>
      (Finset.range (Kval M)).sum (fun ℓ => (sliceSet (T ∩ axes h) b y ℓ).card)) = M h := by
  have hdisj : Disjoint (T ∩ axes h) (axes h \ T) := by
    rw [Finset.disjoint_left]
    intro x hxA hxR
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hxA hxR
    exact hxR.2 hxA.1
  have hunion : (T ∩ axes h) ∪ (axes h \ T) = axes h := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hinner : ∀ y ∈ (axes h \ T).powerset,
      (Finset.range (Kval M)).sum (fun ℓ => (sliceSet (T ∩ axes h) b y ℓ).card) =
        (T ∩ axes h).powerset.sum (fun z => (b (z ∪ y)).val) := by
    intro y _
    have h1 : ∀ ℓ ∈ Finset.range (Kval M),
        (sliceSet (T ∩ axes h) b y ℓ).card =
          (T ∩ axes h).powerset.sum (fun z => if ℓ < (b (z ∪ y)).val then 1 else 0) := by
      intro ℓ _
      unfold sliceSet
      rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.card_filter]
    exact card_range_filter_lt (Kval M) (b (z ∪ y)).val (b (z ∪ y)).isLt
  rw [Finset.sum_congr rfl hinner, ← powerset_split_sum hdisj hunion (fun x => (b x).val)]
  have hfull : (axes h).powerset.sum (fun x => (b x).val) =
      (Finset.univ : Finset (Finset (Fin n))).sum (fun x => (b x).val) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hnot
    simp only [Finset.mem_powerset] at hnot
    exact hb.2 x hnot
  rw [hfull, hb.1]

lemma flips_sum_le_cap {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (b : Finset (Fin n) → Fin (Kval M)) (hb : allowedD axes M h b)
    (T : Finset (Fin n)) :
    T.sum (flipsD b) ≤ cap axes M h T := by
  have hT_eq_A : T.sum (flipsD b) = (T ∩ axes h).sum (flipsD b) := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hiT hiA
    have hnot : i ∉ axes h := by
      intro hmem
      exact hiA (Finset.mem_inter.mpr ⟨hiT, hmem⟩)
    unfold flipsD
    apply Finset.sum_eq_zero
    intro x _
    have hnsub : ¬ insert i x ⊆ axes h := by
      intro hsub
      exact hnot (hsub (Finset.mem_insert_self i x))
    rw [hb.2 (insert i x) hnsub]
    simp
  rw [hT_eq_A]
  have hsum_edges : (T ∩ axes h).sum (flipsD b) =
      (axes h \ T).powerset.sum (fun y =>
        (Finset.range (Kval M)).sum (fun ℓ =>
          cubeEdges (T ∩ axes h) (sliceSet (T ∩ axes h) b y ℓ))) := by
    rw [Finset.sum_congr rfl (fun i hi => flips_eq_sum_edges axes M h b hb T hi)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    rfl
  rw [hsum_edges]
  have hbound : (axes h \ T).powerset.sum (fun y =>
        (Finset.range (Kval M)).sum (fun ℓ =>
          cubeEdges (T ∩ axes h) (sliceSet (T ∩ axes h) b y ℓ))) ≤
      (axes h \ T).powerset.sum (fun y =>
        (Finset.range (Kval M)).sum (fun ℓ =>
          (Finset.range (T ∩ axes h).card).sum
            (fun j => digit (sliceSet (T ∩ axes h) b y ℓ).card j))) := by
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro ℓ _
    apply cubeEdges_le_sum_digit
    intro z hz
    simp only [sliceSet, Finset.mem_filter, Finset.mem_powerset] at hz
    exact hz.1
  have hswap : (axes h \ T).powerset.sum (fun y =>
        (Finset.range (Kval M)).sum (fun ℓ =>
          (Finset.range (T ∩ axes h).card).sum
            (fun j => digit (sliceSet (T ∩ axes h) b y ℓ).card j))) =
      (Finset.range (T ∩ axes h).card).sum (fun j =>
        (axes h \ T).powerset.sum (fun y =>
          (Finset.range (Kval M)).sum
            (fun ℓ => digit (sliceSet (T ∩ axes h) b y ℓ).card j))) := by
    have h1 : ∀ y ∈ (axes h \ T).powerset,
        (Finset.range (Kval M)).sum (fun ℓ =>
          (Finset.range (T ∩ axes h).card).sum
            (fun j => digit (sliceSet (T ∩ axes h) b y ℓ).card j)) =
        (Finset.range (T ∩ axes h).card).sum (fun j =>
          (Finset.range (Kval M)).sum
            (fun ℓ => digit (sliceSet (T ∩ axes h) b y ℓ).card j)) := by
      intro y _
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_comm
  have hsuper : (Finset.range (T ∩ axes h).card).sum (fun j =>
        (axes h \ T).powerset.sum (fun y =>
          (Finset.range (Kval M)).sum
            (fun ℓ => digit (sliceSet (T ∩ axes h) b y ℓ).card j))) ≤
      (Finset.range (T ∩ axes h).card).sum (fun j =>
        digit ((axes h \ T).powerset.sum (fun y =>
          (Finset.range (Kval M)).sum (fun ℓ => (sliceSet (T ∩ axes h) b y ℓ).card))) j) := by
    apply Finset.sum_le_sum
    intro j _
    calc
      (axes h \ T).powerset.sum (fun y =>
          (Finset.range (Kval M)).sum (fun ℓ => digit (sliceSet (T ∩ axes h) b y ℓ).card j))
        ≤ (axes h \ T).powerset.sum (fun y =>
            digit ((Finset.range (Kval M)).sum (fun ℓ => (sliceSet (T ∩ axes h) b y ℓ).card)) j) := by
          apply Finset.sum_le_sum
          intro y _
          exact sum_digit_le_digit_sum _ (fun ℓ => (sliceSet (T ∩ axes h) b y ℓ).card) j
      _ ≤ digit ((axes h \ T).powerset.sum (fun y =>
            (Finset.range (Kval M)).sum (fun ℓ => (sliceSet (T ∩ axes h) b y ℓ).card))) j :=
          sum_digit_le_digit_sum _ (fun y =>
            (Finset.range (Kval M)).sum (fun ℓ => (sliceSet (T ∩ axes h) b y ℓ).card)) j
  calc
    (axes h \ T).powerset.sum (fun y =>
        (Finset.range (Kval M)).sum (fun ℓ =>
          cubeEdges (T ∩ axes h) (sliceSet (T ∩ axes h) b y ℓ)))
      ≤ (axes h \ T).powerset.sum (fun y =>
          (Finset.range (Kval M)).sum (fun ℓ =>
            (Finset.range (T ∩ axes h).card).sum
              (fun j => digit (sliceSet (T ∩ axes h) b y ℓ).card j))) := hbound
    _ = (Finset.range (T ∩ axes h).card).sum (fun j =>
          (axes h \ T).powerset.sum (fun y =>
            (Finset.range (Kval M)).sum
              (fun ℓ => digit (sliceSet (T ∩ axes h) b y ℓ).card j))) := hswap
    _ ≤ (Finset.range (T ∩ axes h).card).sum (fun j =>
          digit ((axes h \ T).powerset.sum (fun y =>
            (Finset.range (Kval M)).sum (fun ℓ => (sliceSet (T ∩ axes h) b y ℓ).card))) j) := hsuper
    _ = cap axes M h T := by
        rw [sum_card_sliceSet axes M h b hb T]
        unfold cap
        rfl

lemma backward_dir {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (q : Fin n → Nat)
    (h : ∃ L : Nat, 0 < L ∧ ∃ a : Fin f → (Finset (Fin n) → Fin (Kval M)) → Nat,
      (∀ h, (∑ b, a h b) = L) ∧
      (∀ h b, 0 < a h b → allowedD axes M h b) ∧
      (∑ h : Fin f, ((Finset.univ.filter (fun b => 0 < a h b)).card - 1)) ≤ n - 1 ∧
      ∀ i, L * q i ≤ ∑ h : Fin f, ∑ b, a h b * flipsD b i) :
    ∀ T : Finset (Fin n), T.sum q ≤ ∑ h, cap axes M h T := by
  rcases h with ⟨L, hLpos, a, hrow, hall, _, hcov⟩
  intro T
  apply Nat.le_of_mul_le_mul_left _ hLpos
  calc
    L * T.sum q = T.sum (fun i => L * q i) := Finset.mul_sum T q L
    _ ≤ T.sum (fun i => ∑ h : Fin f, ∑ b, a h b * flipsD b i) := by
        apply Finset.sum_le_sum
        intro i _
        exact hcov i
    _ = ∑ h : Fin f, ∑ b, a h b * T.sum (flipsD b) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [← Finset.mul_sum]
    _ ≤ ∑ h : Fin f, ∑ b, a h b * cap axes M h T := by
        apply Finset.sum_le_sum
        intro h _
        apply Finset.sum_le_sum
        intro b _
        by_cases hpos : 0 < a h b
        · exact Nat.mul_le_mul_left _ (flips_sum_le_cap axes M h b (hall h b hpos) T)
        · have hz : a h b = 0 := by omega
          rw [hz]
          simp
    _ = ∑ h : Fin f, L * cap axes M h T := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← Finset.sum_mul, hrow h]
    _ = L * ∑ h : Fin f, cap axes M h T := (Finset.mul_sum _ _ L).symm

lemma sub_two_pow_testBit {t j : Nat} (ht : t.testBit j = true) :
    2 ^ j ≤ t ∧ (t - 2 ^ j).testBit j = false ∧
      ∀ k : Nat, k ≠ j → (t - 2 ^ j).testBit k = t.testBit k := by
  have hH : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hge : 2 ^ j ≤ t := by
    by_contra hlt
    have hlt' : t < 2 ^ j := Nat.lt_of_not_ge hlt
    have hf := testBit_false_of_lt_two_pow hlt'
    rw [hf] at ht
    contradiction
  set u := t - 2 ^ j
  have htu : t = u + 2 ^ j := (Nat.sub_add_cancel hge).symm
  have hu_j : u.testBit j = false := by
    have h1 := ht
    rw [Nat.testBit_eq_decide_div_mod_eq, htu, Nat.add_div_right u hH] at h1
    simp only [decide_eq_true_eq] at h1
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_false_iff_not]
    omega
  refine ⟨hge, hu_j, ?_⟩
  intro k hkj
  rcases Nat.lt_or_gt_of_ne hkj with hlt | hgt
  · have hkpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hpow : 2 ^ j = 2 ^ k * (2 * 2 ^ (j - k - 1)) := by
      have hexp : j = k + (1 + (j - k - 1)) := by omega
      conv_lhs => rw [hexp, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hdiv : t / 2 ^ k = u / 2 ^ k + 2 * 2 ^ (j - k - 1) := by
      rw [htu, hpow, Nat.add_mul_div_left u _ hkpos]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv,
      Nat.add_mul_mod_self_left]
  · have hPpos : 0 < 2 ^ (j + 1) := Nat.pow_pos (by decide)
    have hkpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hdivP : 2 ^ k = 2 ^ (j + 1) * 2 ^ (k - j - 1) := by
      have hexp : k = (j + 1) + (k - j - 1) := by omega
      conv_lhs => rw [hexp, Nat.pow_add]
    have humod_lt : u % 2 ^ (j + 1) < 2 ^ j := by
      by_contra hge'
      have hge'' : 2 ^ j ≤ u % 2 ^ (j + 1) := Nat.le_of_not_lt hge'
      have htrue := (testBit_iff_mod u j).mpr hge''
      rw [hu_j] at htrue
      contradiction
    have hrem_eq : (u % 2 ^ k) % 2 ^ (j + 1) = u % 2 ^ (j + 1) := by
      have h1 : u = 2 ^ (j + 1) * (2 ^ (k - j - 1) * (u / 2 ^ k)) + u % 2 ^ k := by
        calc
          u = 2 ^ k * (u / 2 ^ k) + u % 2 ^ k := (Nat.div_add_mod u (2 ^ k)).symm
          _ = 2 ^ (j + 1) * (2 ^ (k - j - 1) * (u / 2 ^ k)) + u % 2 ^ k := by rw [hdivP]; ring
      conv_rhs => rw [h1]
      rw [Nat.mul_add_mod]
    have hq_lt : (u % 2 ^ k) / 2 ^ (j + 1) < 2 ^ (k - j - 1) := by
      apply Nat.div_lt_of_lt_mul
      rw [← hdivP]
      exact Nat.mod_lt u hkpos
    have hrem_sum_lt : u % 2 ^ k + 2 ^ j < 2 ^ k := by
      have hsplit : 2 ^ (j + 1) * ((u % 2 ^ k) / 2 ^ (j + 1)) + (u % 2 ^ k) % 2 ^ (j + 1) =
          u % 2 ^ k := Nat.div_add_mod (u % 2 ^ k) (2 ^ (j + 1))
      have hP2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      have hbound : 2 ^ (j + 1) * ((u % 2 ^ k) / 2 ^ (j + 1) + 1) ≤ 2 ^ k := by
        conv_rhs => rw [hdivP]
        exact Nat.mul_le_mul_left _ hq_lt
      have hexp : 2 ^ (j + 1) * ((u % 2 ^ k) / 2 ^ (j + 1) + 1) =
          2 ^ (j + 1) * ((u % 2 ^ k) / 2 ^ (j + 1)) + 2 ^ (j + 1) := by ring
      omega
    have hdiv_eq : t / 2 ^ k = u / 2 ^ k := by
      have h1 : t = 2 ^ k * (u / 2 ^ k) + (u % 2 ^ k + 2 ^ j) := by
        have := Nat.div_add_mod u (2 ^ k)
        omega
      rw [h1, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hrem_sum_lt, Nat.add_zero]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]

def rankIn {n f : Nat} (axes : Fin f → Finset (Fin n)) (h : Fin f)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : Nat :=
  ((axes h).filter (fun j => (π.symm j).val < (π.symm i).val)).card

lemma rankIn_strictMono {n f : Nat} (axes : Fin f → Finset (Fin n)) (h : Fin f)
    (π : Equiv.Perm (Fin n)) {i1 i2 : Fin n} (hi1 : i1 ∈ axes h)
    (hlt : (π.symm i1).val < (π.symm i2).val) :
    rankIn axes h π i1 < rankIn axes h π i2 := by
  unfold rankIn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i1, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      exact ⟨hi1, hlt⟩
    · simp only [Finset.mem_filter, not_and, not_lt]
      intro _
      exact Nat.le_refl _
  · intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, Nat.lt_trans hj.2 hlt⟩

lemma rankIn_inj {n f : Nat} (axes : Fin f → Finset (Fin n)) (h : Fin f)
    (π : Equiv.Perm (Fin n)) {i1 i2 : Fin n} (hi1 : i1 ∈ axes h) (hi2 : i2 ∈ axes h)
    (heq : rankIn axes h π i1 = rankIn axes h π i2) :
    i1 = i2 := by
  rcases Nat.lt_trichotomy (π.symm i1).val (π.symm i2).val with hlt | heqv | hgt
  · exact False.elim (Nat.ne_of_lt (rankIn_strictMono axes h π hi1 hlt) heq)
  · exact π.symm.injective (Fin.ext heqv)
  · exact False.elim (Nat.ne_of_gt (rankIn_strictMono axes h π hi2 hgt) heq)

def prefSet {n : Nat} (π : Equiv.Perm (Fin n)) (r : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => (π.symm i).val < r)

lemma rankIn_lt_card_inter {n f : Nat} (axes : Fin f → Finset (Fin n)) (h : Fin f)
    (π : Equiv.Perm (Fin n)) (r : Nat) {i : Fin n} (hi : i ∈ prefSet π r ∩ axes h) :
    rankIn axes h π i < (prefSet π r ∩ axes h).card := by
  unfold rankIn
  simp only [prefSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, ?_, ?_⟩
    · simp only [prefSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    · simp only [Finset.mem_filter, not_and, not_lt]
      intro _
      exact Nat.le_refl _
  · intro j hj
    simp only [Finset.mem_filter, prefSet, Finset.mem_inter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨Nat.lt_trans hj.2 hi.1, hj.1⟩

lemma rankIn_image_inter {n f : Nat} (axes : Fin f → Finset (Fin n)) (h : Fin f)
    (π : Equiv.Perm (Fin n)) (r : Nat) :
    (prefSet π r ∩ axes h).image (rankIn axes h π) =
      Finset.range (prefSet π r ∩ axes h).card := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
    rcases hk with ⟨i, hi, rfl⟩
    exact rankIn_lt_card_inter axes h π r hi
  · rw [Finset.card_range, Finset.card_image_of_injOn]
    intro i1 hi1 i2 hi2 heq
    exact rankIn_inj axes h π (Finset.mem_inter.mp hi1).2 (Finset.mem_inter.mp hi2).2 heq

def vert {n f : Nat} (axes : Fin f → Finset (Fin n)) (h : Fin f)
    (π : Equiv.Perm (Fin n)) (t : Nat) : Finset (Fin n) :=
  (axes h).filter (fun i => t.testBit (rankIn axes h π i))

def binCount {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat) (h : Fin f)
    (π : Equiv.Perm (Fin n)) (x : Finset (Fin n)) : Nat :=
  ((Finset.range (M h)).filter (fun t => vert axes h π t = x)).card

lemma binCount_lt_K {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (π : Equiv.Perm (Fin n)) (x : Finset (Fin n)) :
    binCount axes M h π x < Kval M := by
  unfold binCount Kval
  have h1 : ((Finset.range (M h)).filter (fun t => vert axes h π t = x)).card ≤ M h := by
    calc
      ((Finset.range (M h)).filter (fun t => vert axes h π t = x)).card
        ≤ (Finset.range (M h)).card := Finset.card_filter_le _ _
      _ = M h := Finset.card_range (M h)
  have h2 : M h ≤ ∑ h' : Fin f, M h' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
  omega

def binPlace {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat) (h : Fin f)
    (π : Equiv.Perm (Fin n)) : Finset (Fin n) → Fin (Kval M) :=
  fun x => ⟨binCount axes M h π x, binCount_lt_K axes M h π x⟩

lemma binPlace_allowed {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (π : Equiv.Perm (Fin n)) :
    allowedD axes M h (binPlace axes M h π) := by
  constructor
  · change (Finset.univ : Finset (Finset (Fin n))).sum (binCount axes M h π) = M h
    unfold binCount
    rw [← Finset.card_eq_sum_card_fiberwise (f := vert axes h π)]
    · exact Finset.card_range (M h)
    · intro t _
      exact Finset.mem_univ _
  · intro x hnsub
    change binCount axes M h π x = 0
    unfold binCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ heq
    apply hnsub
    rw [← heq]
    exact Finset.filter_subset _ _

lemma binCount_insert_le {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (π : Equiv.Perm (Fin n)) {i : Fin n} (hi : i ∈ axes h)
    {x : Finset (Fin n)} (hni : i ∉ x) :
    binCount axes M h π (insert i x) ≤ binCount axes M h π x := by
  unfold binCount
  set j := rankIn axes h π i
  apply Finset.card_le_card_of_injOn (fun t => t - 2 ^ j)
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
    have hmem : i ∈ vert axes h π t := ht.2.symm ▸ Finset.mem_insert_self i x
    simp only [vert, Finset.mem_filter] at hmem
    have hbit : t.testBit j = true := hmem.2
    obtain ⟨hge, hfj, hother⟩ := sub_two_pow_testBit hbit
    have hH : 0 < 2 ^ j := Nat.pow_pos (by decide)
    refine ⟨by omega, ?_⟩
    ext u
    simp only [vert, Finset.mem_filter]
    constructor
    · intro ⟨huA, hubit⟩
      have hui : u ≠ i := by
        intro heq
        subst heq
        rw [hfj] at hubit
        contradiction
      have hrne : rankIn axes h π u ≠ j := fun heq => hui (rankIn_inj axes h π huA hi heq)
      rw [hother _ hrne] at hubit
      have huin : u ∈ insert i x := ht.2 ▸ Finset.mem_filter.mpr ⟨huA, hubit⟩
      exact (Finset.mem_insert.mp huin).resolve_left hui
    · intro hux
      have hui : u ≠ i := fun heq => hni (heq ▸ hux)
      have huin : u ∈ vert axes h π t := ht.2.symm ▸ Finset.mem_insert_of_mem hux
      simp only [vert, Finset.mem_filter] at huin
      have hrne : rankIn axes h π u ≠ j := fun heq => hui (rankIn_inj axes h π huin.1 hi heq)
      exact ⟨huin.1, (hother _ hrne).trans huin.2⟩
  · intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_coe, Finset.mem_filter] at ht1 ht2
    dsimp only [j] at heq
    have hm1 : i ∈ vert axes h π t1 := ht1.2.symm ▸ Finset.mem_insert_self i x
    have hm2 : i ∈ vert axes h π t2 := ht2.2.symm ▸ Finset.mem_insert_self i x
    simp only [vert, Finset.mem_filter] at hm1 hm2
    have hge1 := (sub_two_pow_testBit hm1.2).1
    have hge2 := (sub_two_pow_testBit hm2.2).1
    omega

lemma flips_binPlace {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    flipsD (binPlace axes M h π) i =
      if i ∈ axes h then digit (M h) (rankIn axes h π i) else 0 := by
  by_cases hi : i ∈ axes h
  · rw [if_pos hi]
    unfold flipsD
    have hmin : ∀ x ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x),
        min (binPlace axes M h π x).val (binPlace axes M h π (insert i x)).val =
          binCount axes M h π (insert i x) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Nat.min_eq_right (binCount_insert_le axes M h π hi hx)
    rw [Finset.sum_congr rfl hmin]
    have hbij : ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).sum
          (fun x => binCount axes M h π (insert i x)) =
        ((Finset.univ : Finset (Finset (Fin n))).filter (fun y => i ∈ y)).sum
          (fun y => binCount axes M h π y) := by
      apply Finset.sum_bij (fun x _ => insert i x)
      · intro x _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_insert_self i x
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        have h1 := Finset.erase_insert hx1
        have h2 := Finset.erase_insert hx2
        rw [← h1, ← h2, heq]
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨y.erase i, ?_, Finset.insert_erase hy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.notMem_erase i y
      · intro x _
        rfl
    rw [hbij]
    unfold binCount
    have hfib : ((Finset.univ : Finset (Finset (Fin n))).filter (fun y => i ∈ y)).sum
          (fun y => ((Finset.range (M h)).filter (fun t => vert axes h π t = y)).card) =
        ((Finset.range (M h)).filter (fun t => i ∈ vert axes h π t)).card := by
      symm
      rw [Finset.card_eq_sum_card_fiberwise (f := vert axes h π)
        (t := (Finset.univ : Finset (Finset (Fin n))).filter (fun y => i ∈ y))]
      · apply Finset.sum_congr rfl
        intro y hy
        congr 1
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        constructor
        · rintro ⟨⟨ht, _⟩, heq⟩
          exact ⟨ht, heq⟩
        · rintro ⟨ht, heq⟩
          exact ⟨⟨ht, heq.symm ▸ hy⟩, heq⟩
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht.2
    rw [hfib, digit_eq_digitS, digitS, ← Finset.card_filter]
    congr 1
    ext t
    simp [vert, hi]
  · rw [if_neg hi]
    unfold flipsD
    apply Finset.sum_eq_zero
    intro x _
    have hnsub : ¬ insert i x ⊆ axes h := by
      intro hsub
      exact hi (hsub (Finset.mem_insert_self i x))
    rw [(binPlace_allowed axes M h π).2 (insert i x) hnsub]
    simp

lemma sum_flips_binPlace_prefSet {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (π : Equiv.Perm (Fin n)) (r : Nat) :
    (prefSet π r).sum (flipsD (binPlace axes M h π)) = cap axes M h (prefSet π r) := by
  have h1 : (prefSet π r).sum (flipsD (binPlace axes M h π)) =
      (prefSet π r ∩ axes h).sum (fun i => digit (M h) (rankIn axes h π i)) := by
    have hsub : (prefSet π r ∩ axes h).sum (flipsD (binPlace axes M h π)) =
        (prefSet π r).sum (flipsD (binPlace axes M h π)) := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro i hi hnot
      have hna : i ∉ axes h := fun ha => hnot (Finset.mem_inter.mpr ⟨hi, ha⟩)
      rw [flips_binPlace, if_neg hna]
    rw [← hsub]
    apply Finset.sum_congr rfl
    intro i hi
    rw [flips_binPlace, if_pos (Finset.mem_inter.mp hi).2]
  rw [h1, cap, ← rankIn_image_inter axes h π r, Finset.sum_image]
  intro i1 hi1 i2 hi2 heq
  exact rankIn_inj axes h π (Finset.mem_inter.mp hi1).2 (Finset.mem_inter.mp hi2).2 heq

lemma sum_flips_binPlace_univ {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (π : Equiv.Perm (Fin n)) :
    (Finset.univ : Finset (Fin n)).sum (flipsD (binPlace axes M h π)) =
      cap axes M h Finset.univ := by
  have huniv : prefSet π n = Finset.univ := by
    ext i
    simp [prefSet, (π.symm i).isLt]
  rw [← huniv]
  exact sum_flips_binPlace_prefSet axes M h π n

def gVal {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (T : Finset (Fin n)) : Nat :=
  ∑ h : Fin f, cap axes M h T

def greedyVec {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : Nat :=
  ∑ h : Fin f, flipsD (binPlace axes M h π) i

lemma gVal_empty {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat) :
    gVal axes M ∅ = 0 := by
  simp [gVal, cap]

lemma sum_range_submod (u : Nat → Nat) (hu : ∀ a b, a ≤ b → u b ≤ u a)
    {a b c d : Nat} (hsum : a + b = c + d) (hda : d ≤ a) (hac : a ≤ c) :
    (Finset.range c).sum u + (Finset.range d).sum u ≤
      (Finset.range a).sum u + (Finset.range b).sum u := by
  have h1 : (Finset.range c).sum u =
      (Finset.range a).sum u + (Finset.range (c - a)).sum (fun t => u (a + t)) := by
    have hc : c = a + (c - a) := by omega
    conv_lhs => rw [hc, Finset.sum_range_add]
  have h2 : (Finset.range b).sum u =
      (Finset.range d).sum u + (Finset.range (b - d)).sum (fun t => u (d + t)) := by
    have hb : b = d + (b - d) := by omega
    conv_lhs => rw [hb, Finset.sum_range_add]
  have hdiff : c - a = b - d := by omega
  rw [h1, h2, hdiff]
  have hle : (Finset.range (b - d)).sum (fun t => u (a + t)) ≤
      (Finset.range (b - d)).sum (fun t => u (d + t)) := by
    apply Finset.sum_le_sum
    intro t _
    exact hu (d + t) (a + t) (by omega)
  omega

lemma gVal_submod {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (S T : Finset (Fin n)) :
    gVal axes M (S ∪ T) + gVal axes M (S ∩ T) ≤ gVal axes M S + gVal axes M T := by
  unfold gVal
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h _
  unfold cap
  have hu : (S ∪ T) ∩ axes h = (S ∩ axes h) ∪ (T ∩ axes h) := Finset.union_inter_distrib_right S T (axes h)
  have hi : (S ∩ T) ∩ axes h = (S ∩ axes h) ∩ (T ∩ axes h) := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [hu, hi]
  have hcard := Finset.card_union_add_card_inter (S ∩ axes h) (T ∩ axes h)
  have hda : ((S ∩ axes h) ∩ (T ∩ axes h)).card ≤ (S ∩ axes h).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hac : (S ∩ axes h).card ≤ ((S ∩ axes h) ∪ (T ∩ axes h)).card :=
    Finset.card_le_card Finset.subset_union_left
  exact sum_range_submod (digit (M h)) (fun _ _ hle => digit_antitone hle) hcard.symm hda hac

lemma greedyVec_le {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    T.sum (greedyVec axes M π) ≤ gVal axes M T := by
  unfold greedyVec gVal
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro h _
  exact flips_sum_le_cap axes M h (binPlace axes M h π) (binPlace_allowed axes M h π) T

lemma greedyVec_prefSet {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (π : Equiv.Perm (Fin n)) (r : Nat) :
    (prefSet π r).sum (greedyVec axes M π) = gVal axes M (prefSet π r) := by
  unfold greedyVec gVal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  exact sum_flips_binPlace_prefSet axes M h π r

lemma greedyVec_univ {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (π : Equiv.Perm (Fin n)) :
    (Finset.univ : Finset (Fin n)).sum (greedyVec axes M π) = gVal axes M Finset.univ := by
  have huniv : prefSet π n = Finset.univ := by
    ext i
    simp [prefSet, (π.symm i).isLt]
  rw [← huniv]
  exact greedyVec_prefSet axes M π n

lemma tight_nat_union {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (q : Fin n → Nat) (hq : ∀ T, T.sum q ≤ gVal axes M T)
    {A B : Finset (Fin n)} (hA : A.sum q = gVal axes M A) (hB : B.sum q = gVal axes M B) :
    (A ∪ B).sum q = gVal axes M (A ∪ B) := by
  have h1 := gVal_submod axes M A B
  have h2 : (A ∪ B).sum q + (A ∩ B).sum q = A.sum q + B.sum q :=
    Finset.sum_union_inter
  have h3 := hq (A ∪ B)
  have h4 := hq (A ∩ B)
  omega

lemma raise_to_base {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat) :
    ∀ k (q : Fin n → Nat), (∀ T, T.sum q ≤ gVal axes M T) →
      gVal axes M Finset.univ - Finset.univ.sum q = k →
      ∃ q' : Fin n → Nat, (∀ i, q i ≤ q' i) ∧ (∀ T, T.sum q' ≤ gVal axes M T) ∧
        Finset.univ.sum q' = gVal axes M Finset.univ := by
  intro k
  induction k with
  | zero =>
    intro q hq hdiff
    have hle := hq Finset.univ
    exact ⟨q, fun _ => Nat.le_refl _, hq, by omega⟩
  | succ k ih =>
    intro q hq hdiff
    have hlt : Finset.univ.sum q < gVal axes M Finset.univ := by
      have hle := hq Finset.univ
      omega
    have hex : ∃ i : Fin n, ∀ T : Finset (Fin n), i ∈ T → T.sum q < gVal axes M T := by
      by_contra hnone
      push_neg at hnone
      have hcov : ∀ i : Fin n, ∃ T : Finset (Fin n), i ∈ T ∧ T.sum q = gVal axes M T := by
        intro i
        rcases hnone i with ⟨T, hiT, hge⟩
        exact ⟨T, hiT, Nat.le_antisymm (hq T) hge⟩
      choose F hFin hFtight using hcov
      have hall : ∀ S : Finset (Fin n),
          ∃ U : Finset (Fin n), S ⊆ U ∧ U.sum q = gVal axes M U := by
        intro S
        induction S using Finset.induction with
        | empty =>
          exact ⟨∅, Finset.empty_subset _, by simp [gVal_empty]⟩
        | insert a S' _ ihS =>
          rcases ihS with ⟨U, hSU, hUt⟩
          refine ⟨F a ∪ U, ?_, tight_nat_union axes M q hq (hFtight a) hUt⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_union_left U (hFin x)
          · exact Finset.mem_union_right (F a) (hSU hx')
      rcases hall Finset.univ with ⟨U, hsub, hUt⟩
      have hUeq : U = Finset.univ := Finset.eq_univ_of_forall (fun i => hsub (Finset.mem_univ i))
      rw [hUeq] at hUt
      omega
    rcases hex with ⟨i0, hi0⟩
    set q1 : Fin n → Nat := Function.update q i0 (q i0 + 1)
    have hq1_le : ∀ j, q j ≤ q1 j := by
      intro j
      by_cases hj : j = i0
      · subst hj
        simp [q1]
      · simp [q1, hj]
    have hq1_sum : ∀ T : Finset (Fin n), T.sum q1 = T.sum q + if i0 ∈ T then 1 else 0 := by
      intro T
      by_cases hmem : i0 ∈ T
      · have hT1 : q1 i0 + (T.erase i0).sum q1 = T.sum q1 := Finset.add_sum_erase T q1 hmem
        have hT0 : q i0 + (T.erase i0).sum q = T.sum q := Finset.add_sum_erase T q hmem
        have hrest : (T.erase i0).sum q1 = (T.erase i0).sum q := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [q1, (Finset.mem_erase.mp hj).1]
        have hval : q1 i0 = q i0 + 1 := by simp [q1]
        rw [if_pos hmem]
        omega
      · rw [if_neg hmem, Nat.add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ i0 := fun heq => hmem (heq ▸ hj)
        simp [q1, hne]
    have hq1_ok : ∀ T, T.sum q1 ≤ gVal axes M T := by
      intro T
      rw [hq1_sum T]
      by_cases hmem : i0 ∈ T
      · rw [if_pos hmem]
        exact hi0 T hmem
      · rw [if_neg hmem, Nat.add_zero]
        exact hq T
    have hdiff1 : gVal axes M Finset.univ - Finset.univ.sum q1 = k := by
      rw [hq1_sum Finset.univ, if_pos (Finset.mem_univ i0)]
      omega
    rcases ih q1 hq1_ok hdiff1 with ⟨q', h1, h2, h3⟩
    exact ⟨q', fun j => Nat.le_trans (hq1_le j) (h1 j), h2, h3⟩

def gQ {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (T : Finset (Fin n)) : ℚ :=
  (gVal axes M T : ℚ)

def isBase {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (y : Fin n → ℚ) : Prop :=
  (∀ T : Finset (Fin n), T.sum y ≤ gQ axes M T) ∧
    (Finset.univ : Finset (Fin n)).sum y = gQ axes M Finset.univ

def tightFam {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (y : Fin n → ℚ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun T => T.sum y = gQ axes M T)

lemma gQ_submod {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (S T : Finset (Fin n)) :
    gQ axes M (S ∪ T) + gQ axes M (S ∩ T) ≤ gQ axes M S + gQ axes M T := by
  unfold gQ
  exact_mod_cast gVal_submod axes M S T

lemma tightFam_empty {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (y : Fin n → ℚ) : ∅ ∈ tightFam axes M y := by
  rw [tightFam, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by simp [gQ, gVal_empty]⟩

lemma tightFam_univ {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    {y : Fin n → ℚ} (hy : isBase axes M y) : Finset.univ ∈ tightFam axes M y := by
  simp [tightFam, hy.2]

lemma tightFam_union_inter {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    {y : Fin n → ℚ} (hy : isBase axes M y) {A B : Finset (Fin n)}
    (hA : A ∈ tightFam axes M y) (hB : B ∈ tightFam axes M y) :
    A ∪ B ∈ tightFam axes M y ∧ A ∩ B ∈ tightFam axes M y := by
  simp only [tightFam, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB ⊢
  have h1 := gQ_submod axes M A B
  have h2 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := y)
  have h3 := hy.1 (A ∪ B)
  have h4 := hy.1 (A ∩ B)
  constructor <;> linarith

def isChainIn {n : Nat} (F : Finset (Finset (Fin n))) (r : Nat)
    (C : Nat → Finset (Fin n)) : Prop :=
  C 0 = ∅ ∧ C r = Finset.univ ∧
    (∀ k, k ≤ r → C k ∈ F) ∧
    (∀ k, k < r → C k ⊂ C (k + 1))

lemma chain_card_ge {n : Nat} {F : Finset (Finset (Fin n))} {r : Nat}
    {C : Nat → Finset (Fin n)} (hC : isChainIn F r C) :
    ∀ k, k ≤ r → k ≤ (C k).card := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 : (C k).card < (C (k + 1)).card := Finset.card_lt_card (hC.2.2.2 k hk)
    omega

lemma chain_len_le {n : Nat} {F : Finset (Finset (Fin n))} {r : Nat}
    {C : Nat → Finset (Fin n)} (hC : isChainIn F r C) :
    r ≤ n := by
  have h1 := chain_card_ge hC r (Nat.le_refl r)
  rw [hC.2.1, Finset.card_univ, Fintype.card_fin] at h1
  exact h1

lemma exists_max_chain {n : Nat} (hn : 0 < n) (F : Finset (Finset (Fin n)))
    (h0 : ∅ ∈ F) (h1 : Finset.univ ∈ F) :
    ∃ r : Nat, ∃ C : Nat → Finset (Fin n),
      isChainIn F r C ∧
      ∀ k, k < r → ∀ D ∈ F, C k ⊆ D → D ⊆ C (k + 1) → D = C k ∨ D = C (k + 1) := by
  have hex : ∀ m r (C : Nat → Finset (Fin n)), isChainIn F r C → n - r = m →
      ∃ r' : Nat, ∃ C' : Nat → Finset (Fin n),
        isChainIn F r' C' ∧
        ∀ k, k < r' → ∀ D ∈ F, C' k ⊆ D → D ⊆ C' (k + 1) → D = C' k ∨ D = C' (k + 1) := by
    intro m
    induction m with
    | zero =>
      intro r C hC hmr
      refine ⟨r, C, hC, ?_⟩
      intro k hk D _ hsub1 hsub2
      have hle := chain_len_le hC
      have hr : r = n := by omega
      have hcard_eq : ∀ j, j ≤ r → (C j).card = j := by
        intro j hj
        have hge := chain_card_ge hC j hj
        have hstep : ∀ t, j + t ≤ r → (C j).card + t ≤ (C (j + t)).card := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro hjt
            have hprev := iht (by omega)
            have hlt : (C (j + t)).card < (C (j + t + 1)).card :=
              Finset.card_lt_card (hC.2.2.2 (j + t) (by omega))
            have hassoc : j + (t + 1) = j + t + 1 := by omega
            rw [hassoc]
            omega
        have htop := hstep (r - j) (by omega)
        have heqr : j + (r - j) = r := by omega
        rw [heqr, hC.2.1, Finset.card_univ, Fintype.card_fin] at htop
        omega
      have hc1 : (C k).card = k := hcard_eq k (Nat.le_of_lt hk)
      have hc2 : (C (k + 1)).card = k + 1 := hcard_eq (k + 1) hk
      have hD1 : (C k).card ≤ D.card := Finset.card_le_card hsub1
      have hD2 : D.card ≤ (C (k + 1)).card := Finset.card_le_card hsub2
      by_cases heq : D.card = (C k).card
      · exact Or.inl (Finset.eq_of_subset_of_card_le hsub1 (by omega)).symm
      · exact Or.inr (Finset.eq_of_subset_of_card_le hsub2 (by omega))
    | succ m ih =>
      intro r C hC hmr
      by_cases hmax : ∀ k, k < r → ∀ D ∈ F, C k ⊆ D → D ⊆ C (k + 1) → D = C k ∨ D = C (k + 1)
      · exact ⟨r, C, hC, hmax⟩
      · push_neg at hmax
        rcases hmax with ⟨k0, hk0, D, hDF, hsub1, hsub2, hne1, hne2⟩
        set C' : Nat → Finset (Fin n) :=
          fun j => if j ≤ k0 then C j else if j = k0 + 1 then D else C (j - 1)
        have hC' : isChainIn F (r + 1) C' := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [C', hC.1]
          · have h1 : ¬ r + 1 ≤ k0 := by omega
            have h2 : r ≠ k0 := by omega
            simp [C', h1, h2, hC.2.1]
          · intro j hj
            by_cases hle : j ≤ k0
            · simp only [C', if_pos hle]
              exact hC.2.2.1 j (by omega)
            · by_cases heq : j = k0 + 1
              · simp only [C', if_neg hle, if_pos heq]
                exact hDF
              · simp only [C', if_neg hle, if_neg heq]
                exact hC.2.2.1 (j - 1) (by omega)
          · intro j hj
            by_cases hlt : j < k0
            · have h1 : j ≤ k0 := by omega
              have h2 : j + 1 ≤ k0 := by omega
              simp only [C', if_pos h1, if_pos h2]
              exact hC.2.2.2 j (by omega)
            · by_cases heq : j = k0
              · subst heq
                have h1 : j ≤ j := Nat.le_refl _
                have h2 : ¬ j + 1 ≤ j := by omega
                simp only [C', if_pos h1, if_neg h2, if_pos rfl]
                exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, hne1.symm⟩
              · by_cases heq2 : j = k0 + 1
                · subst heq2
                  have h1 : ¬ k0 + 1 ≤ k0 := by omega
                  have h2 : ¬ k0 + 1 + 1 ≤ k0 := by omega
                  have h3 : k0 + 1 + 1 ≠ k0 + 1 := by omega
                  simp only [C', if_neg h1, if_pos rfl, if_neg h2, if_neg h3]
                  have hsub : k0 + 1 + 1 - 1 = k0 + 1 := by omega
                  rw [hsub]
                  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, hne2⟩
                · have h1 : ¬ j ≤ k0 := by omega
                  have h2 : j ≠ k0 + 1 := heq2
                  have h3 : ¬ j + 1 ≤ k0 := by omega
                  have h4 : j + 1 ≠ k0 + 1 := by omega
                  simp only [C', if_neg h1, if_neg h2, if_neg h3, if_neg h4]
                  have hs : j + 1 - 1 = (j - 1) + 1 := by omega
                  rw [hs]
                  exact hC.2.2.2 (j - 1) (by omega)
        have hlen := chain_len_le hC'
        exact ih (r + 1) C' hC' (by omega)
  set C0 : Nat → Finset (Fin n) := fun j => if j = 0 then ∅ else Finset.univ
  have hC0 : isChainIn F 1 C0 := by
    refine ⟨by simp [C0], by simp [C0], ?_, ?_⟩
    · intro k hk
      by_cases hk0 : k = 0
      · simp [C0, hk0, h0]
      · simp [C0, hk0, h1]
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [C0, ite_true, Nat.zero_add, one_ne_zero, ite_false]
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.empty_subset _, ?_⟩
      intro heq
      have hcard : (∅ : Finset (Fin n)).card = (Finset.univ : Finset (Fin n)).card :=
        congrArg Finset.card heq
      simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hcard
      omega
  exact hex (n - 1) 1 C0 hC0 rfl

lemma chain_mono {n : Nat} {F : Finset (Finset (Fin n))} {r : Nat}
    {C : Nat → Finset (Fin n)} (hC : isChainIn F r C) :
    ∀ a b, a ≤ b → b ≤ r → C a ⊆ C b := by
  intro a b hab hbr
  induction hab with
  | refl => exact Finset.Subset.refl _
  | @step m hbm ih =>
    exact Finset.Subset.trans (ih (Nat.le_of_succ_le hbr)) (hC.2.2.2 m hbr).1

lemma perm_refining_chain {n : Nat} (hn : 0 < n) {F : Finset (Finset (Fin n))} {r : Nat}
    {C : Nat → Finset (Fin n)} (hC : isChainIn F r C) :
    ∃ π : Equiv.Perm (Fin n), ∀ m, m ≤ r → C m = prefSet π (C m).card := by
  set layer : Fin n → Nat := fun i => ((Finset.range r).filter (fun k => i ∉ C k)).card
  have hlayer_iff : ∀ m, m ≤ r → ∀ i : Fin n, i ∈ C m ↔ layer i ≤ m := by
    intro m hm i
    constructor
    · intro hi
      have hsub : (Finset.range r).filter (fun k => i ∉ C k) ⊆ Finset.range m := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        by_contra hge
        exact hk.2 (chain_mono hC m k (Nat.le_of_not_lt hge) (Nat.le_of_lt hk.1) hi)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range] at hle
      exact hle
    · intro hle
      by_contra hnot
      have hsub : Finset.range (m + 1) ⊆ (Finset.range r).filter (fun k => i ∉ C k) := by
        intro k hk
        simp only [Finset.mem_range] at hk
        have hkm : k ≤ m := Nat.le_of_lt_succ hk
        have hkr : k < r := by
          by_cases hmr : m = r
          · subst hmr
            rw [hC.2.1] at hnot
            exact False.elim (hnot (Finset.mem_univ i))
          · omega
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hkr, ?_⟩
        intro hik
        exact hnot (chain_mono hC k m hkm hm hik)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      change m + 1 ≤ layer i at hcard
      omega
  set key : Fin n → Nat := fun i => layer i * n + i.val
  have hkey_inj : Function.Injective key := by
    intro i j heq
    have hi := i.isLt
    have hj := j.isLt
    have hdiv : i.val = j.val := by
      have h1 : key i % n = i.val := by
        simp only [key]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have h2 : key j % n = j.val := by
        simp only [key]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [← h1, ← h2, heq]
    exact Fin.ext hdiv
  have hkey_lt : ∀ m, m ≤ r → ∀ i ∈ C m, ∀ j ∉ C m, key i < key j := by
    intro m hm i hi j hj
    have hli : layer i ≤ m := (hlayer_iff m hm i).mp hi
    have hlj : m < layer j := Nat.lt_of_not_ge (fun h => hj ((hlayer_iff m hm j).mpr h))
    have hi_lt := i.isLt
    simp only [key]
    have hstep : (layer i + 1) * n ≤ layer j * n := Nat.mul_le_mul_right n (by omega)
    have hexp : (layer i + 1) * n = layer i * n + n := by ring
    omega
  set pinv : Fin n → Fin n := fun i =>
    ⟨(Finset.univ.filter (fun j : Fin n => key j < key i)).card, by
      have hlt : (Finset.univ.filter (fun j : Fin n => key j < key i)).card <
          (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨i, Finset.mem_univ i, ?_⟩
        simp
      simpa using hlt⟩
  have hpinv_mono : ∀ i j : Fin n, key i < key j → (pinv i).val < (pinv j).val := by
    intro i j hlt
    simp only [pinv]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · simp [hlt]
      · simp
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact Nat.lt_trans ht hlt
  have hpinv_inj : Function.Injective pinv := by
    intro i j heq
    rcases Nat.lt_trichotomy (key i) (key j) with hlt | heqk | hgt
    · exact False.elim (Nat.ne_of_lt (hpinv_mono i j hlt) (congrArg Fin.val heq))
    · exact hkey_inj heqk
    · exact False.elim (Nat.ne_of_gt (hpinv_mono j i hgt) (congrArg Fin.val heq))
  have hpinv_bij : Function.Bijective pinv :=
    (Finite.injective_iff_bijective).mp hpinv_inj
  set π : Equiv.Perm (Fin n) := (Equiv.ofBijective pinv hpinv_bij).symm
  refine ⟨π, ?_⟩
  intro m hm
  ext i
  simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsymm : π.symm i = pinv i := by
    simp [π]
  rw [hsymm]
  constructor
  · intro hi
    simp only [pinv]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, hi, ?_⟩
      simp
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      by_contra hnt
      have hgt := hkey_lt m hm i hi t hnt
      omega
  · intro hlt
    by_contra hni
    have hsub : C m ⊆ Finset.univ.filter (fun j : Fin n => key j < key i) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hkey_lt m hm t ht i hni
    have hcard := Finset.card_le_card hsub
    simp only [pinv] at hlt
    omega

lemma exists_greedy_preserving_tight {n f : Nat} (hn : 0 < n)
    (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    {y : Fin n → ℚ} (hy : isBase axes M y) :
    ∃ π : Equiv.Perm (Fin n), ∀ T ∈ tightFam axes M y,
      T.sum (fun i => (greedyVec axes M π i : ℚ)) = gQ axes M T := by
  obtain ⟨r, C, hC, hmax⟩ := exists_max_chain hn (tightFam axes M y)
    (tightFam_empty axes M y) (tightFam_univ axes M hy)
  obtain ⟨π, hπ⟩ := perm_refining_chain hn hC
  refine ⟨π, ?_⟩
  set v : Fin n → ℚ := fun i => (greedyVec axes M π i : ℚ)
  have hCv : ∀ m, m ≤ r → (C m).sum v = (C m).sum y := by
    intro m hm
    have h1 : (C m).sum v = gQ axes M (C m) := by
      rw [hπ m hm]
      unfold v gQ
      exact_mod_cast greedyVec_prefSet axes M π (C m).card
    have h2 := hC.2.2.1 m hm
    simp only [tightFam, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rw [h1, h2]
  intro T hT
  have hT_eq : T.sum y = gQ axes M T := by
    simp only [tightFam, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact hT
  suffices hstep : ∀ m, m ≤ r → (T ∩ C m).sum v = (T ∩ C m).sum y by
    have htop := hstep r (Nat.le_refl r)
    rw [hC.2.1, Finset.inter_univ] at htop
    rw [htop, hT_eq]
  intro m
  induction m with
  | zero =>
    intro _
    simp [hC.1]
  | succ m ih =>
    intro hm
    set D := (T ∩ C (m + 1)) ∪ C m
    have hCmF := hC.2.2.1 m (Nat.le_of_succ_le hm)
    have hCm1F := hC.2.2.1 (m + 1) hm
    have hTCF : T ∩ C (m + 1) ∈ tightFam axes M y :=
      (tightFam_union_inter axes M hy hT hCm1F).2
    have hDF : D ∈ tightFam axes M y :=
      (tightFam_union_inter axes M hy hTCF hCmF).1
    have hsub1 : C m ⊆ D := Finset.subset_union_right
    have hsub2 : D ⊆ C (m + 1) := Finset.union_subset Finset.inter_subset_right (hC.2.2.2 m hm).1
    rcases hmax m hm D hDF hsub1 hsub2 with hDeq | hDeq
    · have heq : T ∩ C (m + 1) = T ∩ C m := by
        apply Finset.Subset.antisymm
        · intro x hx
          have hxD : x ∈ C m := hDeq ▸ Finset.mem_union_left (C m) hx
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxD⟩
        · exact Finset.inter_subset_inter_left (hC.2.2.2 m hm).1
      rw [heq]
      exact ih (Nat.le_of_succ_le hm)
    · have hsdiff_sub : C (m + 1) \ C m ⊆ T := by
        intro x hx
        simp only [Finset.mem_sdiff] at hx
        have hxD : x ∈ D := hDeq.symm ▸ hx.1
        rcases Finset.mem_union.mp hxD with hxT | hxCm
        · exact (Finset.mem_inter.mp hxT).1
        · exact False.elim (hx.2 hxCm)
      have hun : T ∩ C (m + 1) = (T ∩ C m) ∪ (C (m + 1) \ C m) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxT, hx1⟩
          by_cases hx0 : x ∈ C m
          · exact Or.inl ⟨hxT, hx0⟩
          · exact Or.inr ⟨hx1, hx0⟩
        · rintro (⟨hxT, hx0⟩ | ⟨hx1, hx0⟩)
          · exact ⟨hxT, (hC.2.2.2 m hm).1 hx0⟩
          · exact ⟨hsdiff_sub (Finset.mem_sdiff.mpr ⟨hx1, hx0⟩), hx1⟩
      have hdisj : Disjoint (T ∩ C m) (C (m + 1) \ C m) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      have hsdiff_v : (C (m + 1) \ C m).sum v = (C (m + 1)).sum v - (C m).sum v := by
        have h := Finset.sum_sdiff (hC.2.2.2 m hm).1 (f := v)
        linarith
      have hsdiff_y : (C (m + 1) \ C m).sum y = (C (m + 1)).sum y - (C m).sum y := by
        have h := Finset.sum_sdiff (hC.2.2.2 m hm).1 (f := y)
        linarith
      rw [hun, Finset.sum_union hdisj, Finset.sum_union hdisj, ih (Nat.le_of_succ_le hm),
        hsdiff_v, hsdiff_y, hCv (m + 1) hm, hCv m (Nat.le_of_succ_le hm)]

lemma base_convex_comb {n f : Nat} (hn : 0 < n)
    (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat) :
    ∀ k (y : Fin n → ℚ), isBase axes M y →
      Fintype.card (Finset (Fin n)) - (tightFam axes M y).card ≤ k →
      ∃ c : Equiv.Perm (Fin n) → ℚ,
        (∀ π, 0 ≤ c π) ∧ (∑ π, c π = 1) ∧
        ∀ i : Fin n, ∑ π, c π * (greedyVec axes M π i : ℚ) = y i := by
  intro k
  induction k with
  | zero =>
    intro y hy hk
    have hcard_le : (tightFam axes M y).card ≤ Fintype.card (Finset (Fin n)) :=
      Finset.card_le_univ _
    have hfull : tightFam axes M y = Finset.univ :=
      Finset.eq_univ_of_card _ (by omega)
    obtain ⟨π, hπ⟩ := exists_greedy_preserving_tight hn axes M hy
    refine ⟨fun σ => if σ = π then 1 else 0, ?_, ?_, ?_⟩
    · intro σ
      by_cases hσ : σ = π <;> simp [hσ]
    · simp
    · intro i
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hiT : ({i} : Finset (Fin n)) ∈ tightFam axes M y := by
        rw [hfull]
        exact Finset.mem_univ _
      have h1 := hπ {i} hiT
      have h2 : ({i} : Finset (Fin n)).sum y = gQ axes M {i} := by
        simp only [tightFam, Finset.mem_filter, Finset.mem_univ, true_and] at hiT
        exact hiT
      simpa using h1.trans h2.symm
  | succ k ih =>
    intro y hy hk
    obtain ⟨π, hπ⟩ := exists_greedy_preserving_tight hn axes M hy
    set v : Fin n → ℚ := fun i => (greedyVec axes M π i : ℚ)
    by_cases hyeq : ∀ i : Fin n, v i = y i
    · refine ⟨fun σ => if σ = π then 1 else 0, ?_, ?_, ?_⟩
      · intro σ
        by_cases hσ : σ = π <;> simp [hσ]
      · simp
      · intro i
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact hyeq i
    · have hex_lt : ∃ i : Fin n, v i < y i := by
        by_contra hnone
        push_neg at hnone
        have hall_eq : ∀ i : Fin n, v i = y i := by
          have hsum_v : Finset.univ.sum v = gQ axes M Finset.univ := by
            unfold v gQ
            exact_mod_cast greedyVec_univ axes M π
          have hsum_eq : Finset.univ.sum y = Finset.univ.sum v := hy.2.trans hsum_v.symm
          intro i
          by_contra hne
          have hlt : y i < v i := lt_of_le_of_ne (hnone i) (Ne.symm hne)
          have hlt_sum : Finset.univ.sum y < Finset.univ.sum v :=
            Finset.sum_lt_sum (fun j _ => hnone j) ⟨i, Finset.mem_univ i, hlt⟩
          linarith
        exact hyeq hall_eq
      set Bad : Finset (Finset (Fin n)) := Finset.univ.filter (fun T => T.sum v < T.sum y)
      have hBad_ne : Bad.Nonempty := by
        rcases hex_lt with ⟨i, hi⟩
        exact ⟨{i}, by simp [Bad, hi]⟩
      set ratio : Finset (Fin n) → ℚ := fun T => (gQ axes M T - T.sum y) / (T.sum y - T.sum v)
      obtain ⟨Tstar, hTstar_mem, hTstar_min⟩ := Finset.exists_min_image Bad ratio hBad_ne
      set t : ℚ := ratio Tstar
      have hTstar_not_tight : Tstar ∉ tightFam axes M y := by
        intro hmem
        have hvT := hπ Tstar hmem
        have hyT : Tstar.sum y = gQ axes M Tstar := by
          simp only [tightFam, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem
        have hlt : Tstar.sum v < Tstar.sum y := (Finset.mem_filter.mp hTstar_mem).2
        linarith
      have hTstar_lt_g : Tstar.sum y < gQ axes M Tstar := by
        apply lt_of_le_of_ne (hy.1 Tstar)
        intro heq
        exact hTstar_not_tight (Finset.mem_filter.mpr ⟨Finset.mem_univ Tstar, heq⟩)
      have hTstar_denom : 0 < Tstar.sum y - Tstar.sum v := by
        have hlt : Tstar.sum v < Tstar.sum y := (Finset.mem_filter.mp hTstar_mem).2
        linarith
      have ht_pos : 0 < t := div_pos (by linarith) hTstar_denom
      set y' : Fin n → ℚ := fun i => y i + t * (y i - v i)
      have hy'_sum : ∀ T : Finset (Fin n), T.sum y' = T.sum y + t * (T.sum y - T.sum v) := by
        intro T
        calc
          T.sum y' = T.sum y + T.sum (fun i => t * (y i - v i)) := Finset.sum_add_distrib
          _ = T.sum y + t * T.sum (fun i => y i - v i) := by rw [← Finset.mul_sum]
          _ = T.sum y + t * (T.sum y - T.sum v) := by rw [Finset.sum_sub_distrib]
      have hy'_base : isBase axes M y' := by
        constructor
        · intro T
          rw [hy'_sum T]
          by_cases hlt : T.sum v < T.sum y
          · have hTBad : T ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hlt⟩
            have hle : t ≤ ratio T := hTstar_min T hTBad
            have hpos : 0 < T.sum y - T.sum v := by linarith
            have hmul : t * (T.sum y - T.sum v) ≤ gQ axes M T - T.sum y := by
              have h1 := (le_div_iff₀ hpos).mp hle
              exact h1
            linarith
          · have hnonpos : T.sum y - T.sum v ≤ 0 := by linarith
            have hmul : t * (T.sum y - T.sum v) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hnonpos
            have hle := hy.1 T
            linarith
        · rw [hy'_sum Finset.univ]
          have hsum_v : Finset.univ.sum v = gQ axes M Finset.univ := by
            unfold v gQ
            exact_mod_cast greedyVec_univ axes M π
          rw [hy.2, hsum_v]
          ring
      have htight_sub : tightFam axes M y ⊆ tightFam axes M y' := by
        intro T hT
        simp only [tightFam, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        rw [hy'_sum T, hπ T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩), hT]
        ring
      have hTstar_tight' : Tstar ∈ tightFam axes M y' := by
        simp only [tightFam, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hy'_sum Tstar]
        have hmul : t * (Tstar.sum y - Tstar.sum v) = gQ axes M Tstar - Tstar.sum y :=
          div_mul_cancel₀ _ (ne_of_gt hTstar_denom)
        linarith
      have hcard_lt : (tightFam axes M y).card < (tightFam axes M y').card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_of_subset htight_sub |>.mpr ⟨Tstar, hTstar_tight', hTstar_not_tight⟩
      have hcard_le' : (tightFam axes M y').card ≤ Fintype.card (Finset (Fin n)) :=
        Finset.card_le_univ _
      obtain ⟨c', hc'_nonneg, hc'_sum, hc'_eq⟩ := ih y' hy'_base (by omega)
      have h1t_pos : (0 : ℚ) < 1 + t := by linarith
      have h1t_ne : (1 + t : ℚ) ≠ 0 := ne_of_gt h1t_pos
      set c : Equiv.Perm (Fin n) → ℚ :=
        fun σ => (if σ = π then t / (1 + t) else 0) + (1 / (1 + t)) * c' σ
      refine ⟨c, ?_, ?_, ?_⟩
      · intro σ
        have h1 : 0 ≤ (if σ = π then t / (1 + t) else (0 : ℚ)) := by
          by_cases hσ : σ = π
          · rw [if_pos hσ]
            exact div_nonneg (le_of_lt ht_pos) (le_of_lt h1t_pos)
          · rw [if_neg hσ]
        have h2 : 0 ≤ (1 / (1 + t)) * c' σ :=
          mul_nonneg (div_nonneg (by norm_num) (le_of_lt h1t_pos)) (hc'_nonneg σ)
        linarith
      · calc
          ∑ σ, c σ = (∑ σ, if σ = π then t / (1 + t) else (0 : ℚ)) +
              ∑ σ, (1 / (1 + t)) * c' σ := Finset.sum_add_distrib
          _ = t / (1 + t) + (1 / (1 + t)) * ∑ σ, c' σ := by
              rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ π), ← Finset.mul_sum]
          _ = t / (1 + t) + (1 / (1 + t)) * 1 := by rw [hc'_sum]
          _ = 1 := by field_simp [h1t_ne]; ring
      · intro i
        calc
          ∑ σ, c σ * (greedyVec axes M σ i : ℚ)
            = (∑ σ, (if σ = π then t / (1 + t) else (0 : ℚ)) * (greedyVec axes M σ i : ℚ)) +
              ∑ σ, (1 / (1 + t)) * (c' σ * (greedyVec axes M σ i : ℚ)) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro σ _
                simp only [c]
                ring
          _ = (t / (1 + t)) * v i + (1 / (1 + t)) * ∑ σ, c' σ * (greedyVec axes M σ i : ℚ) := by
                have h1 : (∑ σ, (if σ = π then t / (1 + t) else (0 : ℚ)) *
                    (greedyVec axes M σ i : ℚ)) = (t / (1 + t)) * v i := by
                  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, v]
                rw [h1, ← Finset.mul_sum]
          _ = (t / (1 + t)) * v i + (1 / (1 + t)) * y' i := by rw [hc'_eq i]
          _ = y i := by
                simp only [y']
                field_simp [h1t_ne]
                ring

def goodB {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (h : Fin f) (b : Finset (Fin n) → Fin (Kval M)) : Prop :=
  allowedD axes M h b ∧
    (Finset.univ : Finset (Fin n)).sum (flipsD b) = cap axes M h Finset.univ

def feasibleW {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (q' : Fin n → Nat) (w : Fin f → (Finset (Fin n) → Fin (Kval M)) → ℚ) : Prop :=
  (∀ h b, 0 ≤ w h b) ∧
  (∀ h b, 0 < w h b → goodB axes M h b) ∧
  (∀ h, ∑ b, w h b = 1) ∧
  (∀ i : Fin n, ∑ h : Fin f, ∑ b, w h b * (flipsD b i : ℚ) = (q' i : ℚ))

def suppW {n f : Nat} {M : Fin f → Nat}
    (w : Fin f → (Finset (Fin n) → Fin (Kval M)) → ℚ) (h : Fin f) :
    Finset (Finset (Fin n) → Fin (Kval M)) :=
  Finset.univ.filter (fun b => 0 < w h b)

def totalSuppW {n f : Nat} {M : Fin f → Nat}
    (w : Fin f → (Finset (Fin n) → Fin (Kval M)) → ℚ) : Nat :=
  ∑ h : Fin f, (suppW w h).card

lemma suppW_pos {n f : Nat} {axes : Fin f → Finset (Fin n)} {M : Fin f → Nat}
    {q' : Fin n → Nat} {w : Fin f → (Finset (Fin n) → Fin (Kval M)) → ℚ}
    (hw : feasibleW axes M q' w) (h : Fin f) :
    1 ≤ (suppW w h).card := by
  by_contra hlt
  have hz : (suppW w h).card = 0 := by omega
  have hemp : suppW w h = ∅ := Finset.card_eq_zero.mp hz
  have hall0 : ∀ b, w h b = 0 := by
    intro b
    have hnot : ¬ 0 < w h b := by
      intro hpos
      have hmem : b ∈ suppW w h := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpos⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty b hmem
    linarith [hw.1 h b]
  have hsum := hw.2.2.1 h
  simp only [hall0, Finset.sum_const_zero] at hsum
  norm_num at hsum

lemma support_reduction {n f : Nat} (hn : 0 < n)
    (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat) (q' : Fin n → Nat) :
    ∀ k (w : Fin f → (Finset (Fin n) → Fin (Kval M)) → ℚ),
      feasibleW axes M q' w → totalSuppW w = k →
      ∃ w' : Fin f → (Finset (Fin n) → Fin (Kval M)) → ℚ,
        feasibleW axes M q' w' ∧
        (∑ h : Fin f, ((suppW w' h).card - 1)) ≤ n - 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hw htot
    by_cases hok : (∑ h : Fin f, ((suppW w h).card - 1)) ≤ n - 1
    · exact ⟨w, hw, hok⟩
    · have hge : n ≤ ∑ h : Fin f, ((suppW w h).card - 1) := by omega
      have hsum_add : (∑ h : Fin f, ((suppW w h).card - 1)) + f = totalSuppW w := by
        unfold totalSuppW
        have hf : f = ∑ _h : Fin f, (1 : Nat) := by simp
        conv_lhs => rhs; rw [hf]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro h _
        have hpos := suppW_pos hw h
        omega
      set I := Σ h : Fin f, {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b}
      have hcardI : Fintype.card I = totalSuppW w := by
        unfold totalSuppW suppW
        rw [Fintype.card_sigma]
        apply Finset.sum_congr rfl
        intro h _
        rw [Fintype.card_subtype]
      set T : (I → ℚ) →ₗ[ℚ] (Fin f → ℚ) × (Fin (n - 1) → ℚ) :=
        { toFun := fun u =>
            (fun h => ∑ b : {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b}, u ⟨h, b⟩,
             fun j => ∑ p : I, u p * (flipsD p.2.1 ⟨j.val, by omega⟩ : ℚ))
          map_add' := by
            intro u1 u2
            ext h
            · simp [Finset.sum_add_distrib]
            · simp [add_mul, Finset.sum_add_distrib]
          map_smul' := by
            intro r u
            ext h
            · simp [Finset.mul_sum]
            · simp [mul_assoc, Finset.mul_sum] }
      have hrank_dom : Module.finrank ℚ (I → ℚ) = totalSuppW w := by
        rw [Module.finrank_pi, hcardI]
      have hrank_cod : Module.finrank ℚ ((Fin f → ℚ) × (Fin (n - 1) → ℚ)) = f + (n - 1) := by
        rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
          Fintype.card_fin, Fintype.card_fin]
      have hrank_eq := LinearMap.finrank_range_add_finrank_ker T
      have hrank_rng : Module.finrank ℚ (LinearMap.range T) ≤ f + (n - 1) := by
        rw [← hrank_cod]
        exact Submodule.finrank_le (LinearMap.range T)
      have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker T) := by omega
      have hker_ne : LinearMap.ker T ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hker_pos
        omega
      obtain ⟨u, hu_ker, hu_ne⟩ : ∃ u : I → ℚ, u ∈ LinearMap.ker T ∧ u ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        apply hker_ne
        rw [Submodule.eq_bot_iff]
        exact hnone
      have hu_row : ∀ h : Fin f,
          ∑ b : {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b}, u ⟨h, b⟩ = 0 := by
        intro h
        have h1 : T u = 0 := hu_ker
        have h2 := congrFun (congrArg Prod.fst h1) h
        exact h2
      have hu_flip_lt : ∀ j : Fin (n - 1),
          ∑ p : I, u p * (flipsD p.2.1 ⟨j.val, by omega⟩ : ℚ) = 0 := by
        intro j
        have h1 : T u = 0 := hu_ker
        have h2 := congrFun (congrArg Prod.snd h1) j
        exact h2
      have hu_flip_all : ∀ i : Fin n, ∑ p : I, u p * (flipsD p.2.1 i : ℚ) = 0 := by
        have htot_zero : ∑ i : Fin n, ∑ p : I, u p * (flipsD p.2.1 i : ℚ) = 0 := by
          rw [Finset.sum_comm]
          have h1 : ∑ p : I, ∑ i : Fin n, u p * (flipsD p.2.1 i : ℚ) =
              ∑ p : I, u p * (cap axes M p.1 Finset.univ : ℚ) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [← Finset.mul_sum]
            congr 1
            exact_mod_cast (hw.2.1 p.1 p.2.1 p.2.2).2
          rw [h1, Fintype.sum_sigma]
          apply Finset.sum_eq_zero
          intro h _
          dsimp only
          rw [← Finset.sum_mul, hu_row h, zero_mul]
        set ilast : Fin n := ⟨n - 1, by omega⟩
        have hother_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase ilast,
            ∑ p : I, u p * (flipsD p.2.1 i : ℚ) = 0 := by
          intro i hi
          have hne : i ≠ ilast := (Finset.mem_erase.mp hi).1
          have hlt : i.val < n - 1 := by
            have h1 := i.isLt
            have h2 : i.val ≠ n - 1 := fun heq => hne (Fin.ext heq)
            omega
          exact hu_flip_lt ⟨i.val, hlt⟩
        have hlast_zero : ∑ p : I, u p * (flipsD p.2.1 ilast : ℚ) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast)] at htot_zero
          rw [Finset.sum_eq_zero hother_zero, add_zero] at htot_zero
          exact htot_zero
        intro i
        by_cases hi : i = ilast
        · subst hi
          exact hlast_zero
        · exact hother_zero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      obtain ⟨p0, hp0⟩ : ∃ p0 : I, u p0 ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        exact hu_ne (funext hnone)
      set v : I → ℚ := if u p0 < 0 then u else -u
      have hv_p0 : v p0 < 0 := by
        by_cases hneg : u p0 < 0
        · simp [v, hneg]
        · simp only [v, if_neg hneg, Pi.neg_apply]
          have hpos : 0 < u p0 := lt_of_le_of_ne (not_lt.mp hneg) hp0.symm
          linarith
      have hv_row : ∀ h : Fin f,
          ∑ b : {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b}, v ⟨h, b⟩ = 0 := by
        intro h
        by_cases hneg : u p0 < 0
        · simp only [v, if_pos hneg]
          exact hu_row h
        · simp only [v, if_neg hneg, Pi.neg_apply, Finset.sum_neg_distrib, hu_row h, neg_zero]
      have hv_flip : ∀ i : Fin n, ∑ p : I, v p * (flipsD p.2.1 i : ℚ) = 0 := by
        intro i
        by_cases hneg : u p0 < 0
        · simp only [v, if_pos hneg]
          exact hu_flip_all i
        · simp only [v, if_neg hneg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
            hu_flip_all i, neg_zero]
      set Neg : Finset I := Finset.univ.filter (fun p => v p < 0)
      have hNeg_ne : Neg.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨Finset.mem_univ p0, hv_p0⟩⟩
      set ratio : I → ℚ := fun p => w p.1 p.2.1 / (- v p)
      obtain ⟨pstar, hpstar_mem, hpstar_min⟩ := Finset.exists_min_image Neg ratio hNeg_ne
      set α : ℚ := ratio pstar
      have hvpstar_neg : v pstar < 0 := (Finset.mem_filter.mp hpstar_mem).2
      have hα_pos : 0 < α := div_pos pstar.2.2 (by linarith)
      set w' : Fin f → (Finset (Fin n) → Fin (Kval M)) → ℚ :=
        fun h b => if hb : 0 < w h b then w h b + α * v ⟨h, ⟨b, hb⟩⟩ else 0
      have hw'_nonneg : ∀ h b, 0 ≤ w' h b := by
        intro h b
        by_cases hb : 0 < w h b
        · simp only [w', dif_pos hb]
          by_cases hvn : v ⟨h, ⟨b, hb⟩⟩ < 0
          · have hmem : (⟨h, ⟨b, hb⟩⟩ : I) ∈ Neg :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvn⟩
            have hle := hpstar_min ⟨h, ⟨b, hb⟩⟩ hmem
            have hpos : 0 < - v ⟨h, ⟨b, hb⟩⟩ := by linarith
            have hmul : α * (- v ⟨h, ⟨b, hb⟩⟩) ≤ w h b := (le_div_iff₀ hpos).mp hle
            linarith
          · have hvge : 0 ≤ v ⟨h, ⟨b, hb⟩⟩ := not_lt.mp hvn
            have hmul : 0 ≤ α * v ⟨h, ⟨b, hb⟩⟩ := mul_nonneg (le_of_lt hα_pos) hvge
            linarith
        · simp [w', dif_neg hb]
      have hw'_supp_sub : ∀ h, suppW w' h ⊆ suppW w h := by
        intro h b hb
        simp only [suppW, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        by_contra hnot
        simp only [w', dif_neg hnot] at hb
        exact lt_irrefl 0 hb
      have hw'_pstar_zero : w' pstar.1 pstar.2.1 = 0 := by
        simp only [w', dif_pos pstar.2.2]
        have hne : (- v pstar : ℚ) ≠ 0 := by linarith
        have hmul : α * (- v pstar) = w pstar.1 pstar.2.1 := div_mul_cancel₀ _ hne
        linarith
      have hw'_good : ∀ h b, 0 < w' h b → goodB axes M h b := by
        intro h b hb
        have hmem : b ∈ suppW w h :=
          hw'_supp_sub h (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
        exact hw.2.1 h b (Finset.mem_filter.mp hmem).2
      have hsum_sub : ∀ (h : Fin f) (g : (Finset (Fin n) → Fin (Kval M)) → ℚ),
          (∀ b, ¬ 0 < w h b → g b = 0) →
          ∑ b, g b = ∑ b : {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b}, g b.1 := by
        intro h g hg
        rw [← Finset.sum_subtype (suppW w h) (fun b => by simp [suppW])]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hnot
        simp only [suppW, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact hg b hnot
      have hw'_row : ∀ h, ∑ b, w' h b = 1 := by
        intro h
        have h1 : ∑ b, w' h b =
            ∑ b : {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b},
              (w h b.1 + α * v ⟨h, b⟩) := by
          rw [hsum_sub h (w' h) (fun b hb => by simp [w', dif_neg hb])]
          apply Finset.sum_congr rfl
          intro b _
          simp [w', dif_pos b.2]
        have h2 : ∑ b, w h b =
            ∑ b : {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b}, w h b.1 := by
          exact hsum_sub h (w h) (fun b hb => le_antisymm (not_lt.mp hb) (hw.1 h b))
        rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hv_row h, mul_zero, add_zero,
          ← h2, hw.2.2.1 h]
      have hw'_flip : ∀ i : Fin n,
          ∑ h : Fin f, ∑ b, w' h b * (flipsD b i : ℚ) = (q' i : ℚ) := by
        intro i
        have h1 : ∀ h : Fin f,
            ∑ b, w' h b * (flipsD b i : ℚ) =
              (∑ b, w h b * (flipsD b i : ℚ)) +
                α * ∑ b : {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b},
                  v ⟨h, b⟩ * (flipsD b.1 i : ℚ) := by
          intro h
          have ha : ∑ b, w' h b * (flipsD b i : ℚ) =
              ∑ b : {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b},
                (w h b.1 * (flipsD b.1 i : ℚ) + α * (v ⟨h, b⟩ * (flipsD b.1 i : ℚ))) := by
            rw [hsum_sub h (fun b => w' h b * (flipsD b i : ℚ))
              (fun b hb => by simp [w', dif_neg hb])]
            apply Finset.sum_congr rfl
            intro b _
            simp only [w', dif_pos b.2]
            ring
          have hb : ∑ b, w h b * (flipsD b i : ℚ) =
              ∑ b : {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b},
                w h b.1 * (flipsD b.1 i : ℚ) := by
            exact hsum_sub h (fun b => w h b * (flipsD b i : ℚ))
              (fun b hb => by rw [le_antisymm (not_lt.mp hb) (hw.1 h b), zero_mul])
          rw [ha, Finset.sum_add_distrib, ← Finset.mul_sum, ← hb]
        have hsig : (∑ h : Fin f, ∑ b : {b : Finset (Fin n) → Fin (Kval M) // 0 < w h b},
              v ⟨h, b⟩ * (flipsD b.1 i : ℚ)) = ∑ p : I, v p * (flipsD p.2.1 i : ℚ) :=
          (Fintype.sum_sigma (fun p : I => v p * (flipsD p.2.1 i : ℚ))).symm
        rw [Finset.sum_congr rfl (fun h _ => h1 h), Finset.sum_add_distrib,
          ← Finset.mul_sum, hsig, hv_flip i, mul_zero, add_zero, hw.2.2.2 i]
      have hw'_feas : feasibleW axes M q' w' := ⟨hw'_nonneg, hw'_good, hw'_row, hw'_flip⟩
      have htot_lt : totalSuppW w' < k := by
        rw [← htot]
        unfold totalSuppW
        apply Finset.sum_lt_sum
        · intro h _
          exact Finset.card_le_card (hw'_supp_sub h)
        · refine ⟨pstar.1, Finset.mem_univ _, ?_⟩
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (hw'_supp_sub pstar.1)]
          refine ⟨pstar.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pstar.2.2⟩, ?_⟩
          simp [suppW, hw'_pstar_zero]
      exact ih (totalSuppW w') htot_lt w' hw'_feas rfl

lemma rat_clear_denom (x : ℚ) (hx : 0 ≤ x) (L : Nat) (hdvd : x.den ∣ L) :
    ((x.num.toNat * (L / x.den) : Nat) : ℚ) = (L : ℚ) * x := by
  have hd_pos : 0 < x.den := x.den_pos
  have hd_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd_pos
  have hnum_nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have htoNat : ((x.num.toNat : Nat) : ℚ) = (x.num : ℚ) := by
    have h1 : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg hnum_nn
    exact_mod_cast h1
  have hmulL : L / x.den * x.den = L := Nat.div_mul_cancel hdvd
  have hmulL_q : ((L / x.den : Nat) : ℚ) * (x.den : ℚ) = (L : ℚ) := by
    exact_mod_cast hmulL
  apply mul_right_cancel₀ hd_ne
  calc
    ((x.num.toNat * (L / x.den) : Nat) : ℚ) * (x.den : ℚ)
      = (x.num : ℚ) * (((L / x.den : Nat) : ℚ) * (x.den : ℚ)) := by
          push_cast
          rw [htoNat]
          ring
    _ = (x.num : ℚ) * (L : ℚ) := by rw [hmulL_q]
    _ = (L : ℚ) * (x * (x.den : ℚ)) := by
          rw [Rat.mul_den_eq_num]
          ring
    _ = (L : ℚ) * x * (x.den : ℚ) := by ring

lemma forward_dir {n f : Nat} (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat)
    (q : Fin n → Nat) (hq : ∀ T : Finset (Fin n), T.sum q ≤ ∑ h, cap axes M h T) :
    ∃ L : Nat, 0 < L ∧ ∃ a : Fin f → (Finset (Fin n) → Fin (Kval M)) → Nat,
      (∀ h, (∑ b, a h b) = L) ∧
      (∀ h b, 0 < a h b → allowedD axes M h b) ∧
      (∑ h : Fin f, ((Finset.univ.filter (fun b => 0 < a h b)).card - 1)) ≤ n - 1 ∧
      ∀ i, L * q i ≤ ∑ h : Fin f, ∑ b, a h b * flipsD b i := by
  by_cases hn : n = 0
  · subst hn
    have hMlt : ∀ h : Fin f, M h < Kval M := by
      intro h
      unfold Kval
      have hle : M h ≤ ∑ h' : Fin f, M h' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
      omega
    set b0 : Fin f → (Finset (Fin 0) → Fin (Kval M)) := fun h _ => ⟨M h, hMlt h⟩
    refine ⟨1, Nat.zero_lt_one, fun h b => if b = b0 h then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro h
      simp
    · intro h b hb
      have heq : b = b0 h := by
        by_contra hne
        simp [hne] at hb
      subst heq
      constructor
      · have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext i
          exact Fin.elim0 i
        rw [huniv]
        simp [b0]
      · intro x hnsub
        exfalso
        apply hnsub
        intro i _
        exact Fin.elim0 i
    · have hzero : ∀ h : Fin f,
          ((Finset.univ.filter (fun b => 0 < (if b = b0 h then 1 else 0))).card - 1) = 0 := by
        intro h
        have hf : Finset.univ.filter (fun b => 0 < (if b = b0 h then 1 else 0)) = {b0 h} := by
          ext b
          by_cases heq : b = b0 h <;> simp [heq]
        rw [hf]
        simp
      simp [hzero]
    · intro i
      exact Fin.elim0 i
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨q', hq_le, hq'_ok, hq'_univ⟩ :=
      raise_to_base axes M (gVal axes M Finset.univ - Finset.univ.sum q) q hq rfl
    set y : Fin n → ℚ := fun i => (q' i : ℚ)
    have hy_base : isBase axes M y := by
      constructor
      · intro T
        unfold y gQ
        exact_mod_cast hq'_ok T
      · unfold y gQ
        exact_mod_cast hq'_univ
    obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ :=
      base_convex_comb hn_pos axes M (Fintype.card (Finset (Fin n)) - (tightFam axes M y).card)
        y hy_base (Nat.le_refl _)
    set w0 : Fin f → (Finset (Fin n) → Fin (Kval M)) → ℚ :=
      fun h b => (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => binPlace axes M h π = b)).sum c
    have hw0_feas : feasibleW axes M q' w0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h b
        exact Finset.sum_nonneg (fun π _ => hc_nn π)
      · intro h b hb
        have hne : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => binPlace axes M h π = b)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          simp only [w0, hemp, Finset.sum_empty] at hb
          exact lt_irrefl 0 hb
        rcases hne with ⟨π, hπ⟩
        have heq : binPlace axes M h π = b := (Finset.mem_filter.mp hπ).2
        rw [← heq]
        exact ⟨binPlace_allowed axes M h π, sum_flips_binPlace_univ axes M h π⟩
      · intro h
        unfold w0
        rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
        exact hc_sum
      · intro i
        have hinner : ∀ h : Fin f,
            ∑ b, w0 h b * (flipsD b i : ℚ) =
              ∑ π : Equiv.Perm (Fin n), c π * (flipsD (binPlace axes M h π) i : ℚ) := by
          intro h
          have h1 : ∀ b, w0 h b * (flipsD b i : ℚ) =
              (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => binPlace axes M h π = b)).sum
                (fun π => c π * (flipsD (binPlace axes M h π) i : ℚ)) := by
            intro b
            unfold w0
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro π hπ
            rw [(Finset.mem_filter.mp hπ).2]
          rw [Finset.sum_congr rfl (fun b _ => h1 b)]
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        rw [Finset.sum_congr rfl (fun h _ => hinner h), Finset.sum_comm]
        have hgreed : ∀ π : Equiv.Perm (Fin n),
            ∑ h : Fin f, c π * (flipsD (binPlace axes M h π) i : ℚ) =
              c π * (greedyVec axes M π i : ℚ) := by
          intro π
          rw [← Finset.mul_sum]
          congr 1
          unfold greedyVec
          exact_mod_cast rfl
        rw [Finset.sum_congr rfl (fun π _ => hgreed π)]
        exact hc_eq i
    obtain ⟨w, hw_feas, hw_supp⟩ := support_reduction hn_pos axes M q' (totalSuppW w0) w0 hw0_feas rfl
    set L : Nat := ∏ h : Fin f, ∏ b, (w h b).den
    have hL_pos : 0 < L :=
      Finset.prod_pos (fun h _ => Finset.prod_pos (fun b _ => (w h b).den_pos))
    have hL_dvd : ∀ h b, (w h b).den ∣ L := by
      intro h b
      have h1 : (w h b).den ∣ ∏ b', (w h b').den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
      have h2 : (∏ b', (w h b').den) ∣ L :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ h)
      exact Nat.dvd_trans h1 h2
    set a : Fin f → (Finset (Fin n) → Fin (Kval M)) → Nat :=
      fun h b => (w h b).num.toNat * (L / (w h b).den)
    have ha_cast : ∀ h b, (a h b : ℚ) = (L : ℚ) * w h b :=
      fun h b => rat_clear_denom (w h b) (hw_feas.1 h b) L (hL_dvd h b)
    have hL_qpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL_pos
    have ha_pos_iff : ∀ h b, 0 < a h b ↔ 0 < w h b := by
      intro h b
      constructor
      · intro hpos
        have hqpos : (0 : ℚ) < (a h b : ℚ) := by exact_mod_cast hpos
        rw [ha_cast h b] at hqpos
        exact pos_of_mul_pos_right hqpos (le_of_lt hL_qpos)
      · intro hpos
        have hqpos : (0 : ℚ) < (a h b : ℚ) := by
          rw [ha_cast h b]
          exact mul_pos hL_qpos hpos
        exact_mod_cast hqpos
    refine ⟨L, hL_pos, a, ?_, ?_, ?_, ?_⟩
    · intro h
      have hqeq : ((∑ b, a h b : Nat) : ℚ) = (L : ℚ) := by
        push_cast
        simp_rw [ha_cast]
        rw [← Finset.mul_sum, hw_feas.2.2.1 h, mul_one]
      exact_mod_cast hqeq
    · intro h b hb
      exact (hw_feas.2.1 h b ((ha_pos_iff h b).mp hb)).1
    · have hfilt_eq : ∀ h : Fin f,
          Finset.univ.filter (fun b => 0 < a h b) = suppW w h := by
        intro h
        ext b
        simp only [suppW, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha_pos_iff h b
      simp_rw [hfilt_eq]
      exact hw_supp
    · intro i
      have hqeq : ((∑ h : Fin f, ∑ b, a h b * flipsD b i : Nat) : ℚ) = ((L * q' i : Nat) : ℚ) := by
        push_cast
        simp_rw [ha_cast, mul_assoc]
        have h1 : ∀ h : Fin f,
            ∑ b, (L : ℚ) * (w h b * (flipsD b i : ℚ)) =
              (L : ℚ) * ∑ b, w h b * (flipsD b i : ℚ) :=
          fun h => (Finset.mul_sum _ _ _).symm
        simp_rw [h1]
        rw [← Finset.mul_sum, hw_feas.2.2.2 i]
      have hneq : ∑ h : Fin f, ∑ b, a h b * flipsD b i = L * q' i := by
        exact_mod_cast hqeq
      rw [hneq]
      exact Nat.mul_le_mul_left L (hq_le i)

lemma main_core (n f : Nat) (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat) (q : Fin n → Nat) :
    (∀ T : Finset (Fin n), T.sum q ≤ ∑ h, cap axes M h T) ↔
      ∃ L : Nat, 0 < L ∧ ∃ a : Fin f → (Finset (Fin n) → Fin (Kval M)) → Nat,
        (∀ h, (∑ b, a h b) = L) ∧
        (∀ h b, 0 < a h b → allowedD axes M h b) ∧
        (∑ h : Fin f, ((Finset.univ.filter (fun b => 0 < a h b)).card - 1)) ≤ n - 1 ∧
        ∀ i, L * q i ≤ ∑ h : Fin f, ∑ b, a h b * flipsD b i :=
  ⟨forward_dir axes M q, backward_dir axes M q⟩

lemma main :
    ∀ (n f : Nat) (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat) (q : Fin n → Nat),
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      let W := Finset (Fin n)
      let K := 1 + ∑ h : Fin f, M h
      let B := W → Fin K
      let allowed := fun (h : Fin f) (b : B) =>
        (∑ x : W, (b x).val) = M h ∧ ∀ x : W, ¬ x ⊆ axes h → (b x).val = 0
      let flips := fun (b : B) (i : Fin n) =>
        ((Finset.univ : Finset W).filter (fun x => i ∉ x)).sum
          (fun x => min (b x).val (b (insert i x)).val)
      let digit := fun (m j : Nat) =>
        m / (2^(j+1)) * 2^j + (m % (2^(j+1)) - 2^j)
      let cap := fun (h : Fin f) (T : W) =>
        (Finset.range ((T ∩ axes h).card)).sum (digit (M h))
      (∀ T : W, T.sum q ≤ ∑ h, cap h T) ↔
        ∃ L : Nat, 0 < L ∧ ∃ a : Fin f → B → Nat,
          (∀ h, (∑ b : B, a h b) = L) ∧
          (∀ h b, 0 < a h b → allowed h b) ∧
          (∑ h : Fin f, (((Finset.univ : Finset B).filter (fun b => 0 < a h b)).card - 1)) ≤ n - 1 ∧
          ∀ i, L * q i ≤ ∑ h : Fin f, ∑ b : B, a h b * flips b i := by
  intro n f axes M q
  have h := main_core n f axes M q
  unfold cap digit Kval allowedD flipsD at h
  convert h using 30

end PEqualNP.Outside.L_lib_1637_aux

theorem PEqualNP.Outside.L_lib_1637 :
∀ (n f : Nat) (axes : Fin f → Finset (Fin n)) (M : Fin f → Nat) (q : Fin n → Nat),
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let K := 1 + ∑ h : Fin f, M h
  let B := W → Fin K
  let allowed := fun (h : Fin f) (b : B) =>
    (∑ x : W, (b x).val) = M h ∧ ∀ x : W, ¬ x ⊆ axes h → (b x).val = 0
  let flips := fun (b : B) (i : Fin n) =>
    ((Finset.univ : Finset W).filter (fun x => i ∉ x)).sum
      (fun x => min (b x).val (b (insert i x)).val)
  let digit := fun (m j : Nat) =>
    m / (2^(j+1)) * 2^j + (m % (2^(j+1)) - 2^j)
  let cap := fun (h : Fin f) (T : W) =>
    (Finset.range ((T ∩ axes h).card)).sum (digit (M h))
  (∀ T : W, T.sum q ≤ ∑ h, cap h T) ↔
    ∃ L : Nat, 0 < L ∧ ∃ a : Fin f → B → Nat,
      (∀ h, (∑ b : B, a h b) = L) ∧
      (∀ h b, 0 < a h b → allowed h b) ∧
      (∑ h : Fin f, (((Finset.univ : Finset B).filter (fun b => 0 < a h b)).card - 1)) ≤ n - 1 ∧
      ∀ i, L * q i ≤ ∑ h : Fin f, ∑ b : B, a h b * flips b i := by
  exact PEqualNP.Outside.L_lib_1637_aux.main
