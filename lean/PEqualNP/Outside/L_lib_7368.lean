import PEqualNP.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_lib_7368

namespace FiniteCase

open Matrix Polynomial

private def template {R : Type} (y a b c d : R) [Zero R] : Matrix (Fin 4) (Fin 4) R :=
  !![y, a, 0, b;
     d, y, b, 0;
     0, c, y, d;
     c, 0, a, y]

set_option maxHeartbeats 0 in
private theorem det_template {R : Type} [CommRing R] (y a b c d : R) :
    (template y a b c d).det = (y^2 - (a*d+b*c))^2 - 4*a*b*c*d := by
  have h12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, template, h12, h32]
  ring

private def entry {R : Type} [Zero R] (a b c d : R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  let P := Matrix.of (fun (i j : Fin 2) =>
    if i.val = 0 ∧ j.val = 1 then a else if i.val = 1 ∧ j.val = 0 then d else 0)
  let Q := Matrix.of (fun (i j : Fin 2) => if i.val ≠ j.val then b else 0)
  let S := Matrix.of (fun (i j : Fin 2) => if i.val ≠ j.val then c else 0)
  Matrix.fromBlocks P Q S P.transpose

private def idx : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm

set_option maxHeartbeats 0 in
theorem finiteOrdinary {R : Type} [CommRing R] (a b c d : R) :
    Matrix.charpoly (entry a b c d) =
      (X ^ 2 - C (a*d+b*c))^2 - C (4*a*b*c*d) := by
  change (Matrix.charmatrix (entry a b c d)).det = _
  rw [← Matrix.det_submatrix_equiv_self idx]
  have entries : (Matrix.charmatrix (entry a b c d)).submatrix idx idx =
      template X (-(C a)) (-(C b)) (-(C c)) (-(C d)) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [entry, template, idx,
      finSumFinEquiv, Fin.addCases, Matrix.submatrix_apply, Function.swap]
  rw [entries, det_template]
  have four : C (4 : R) = (4 : Polynomial R) := by exact map_ofNat C 4
  simp [map_add, map_mul, four]

set_option maxHeartbeats 0 in
theorem finiteReverse {R : Type} [CommRing R] (a b c d : R) :
    Matrix.det ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Polynomial R)) -
      (X : Polynomial R) • Matrix.map (entry a b c d) (fun x => (C x : Polynomial R))) =
      (1 - C (a*d+b*c) * X^2)^2 - C (4*a*b*c*d) * X^4 := by
  rw [← Matrix.det_submatrix_equiv_self idx]
  have entries : ((1 : Matrix (Fin 2 ⊕ Fin 2) _ (Polynomial R)) -
      (X : Polynomial R) • Matrix.map (entry a b c d) (fun x => (C x : Polynomial R))).submatrix idx idx =
      template 1 (-(X*C a)) (-(X*C b)) (-(X*C c)) (-(X*C d)) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [entry, template, idx, finSumFinEquiv,
      Fin.addCases, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Function.swap]
  rw [entries, det_template]
  have four : C (4 : R) = (4 : Polynomial R) := by exact map_ofNat C 4
  simp [map_add, map_mul, four] <;> ring

end FiniteCase
namespace Reflection

open Matrix Polynomial

theorem ordinaryOfReverse {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (k : R) (m : ℕ) (hm : m ≤ Fintype.card n)
    (h : M.charpolyRev = 1 - C k * X^m) :
    M.charpoly = X ^ Fintype.card n - C k * X ^ (Fintype.card n - m) := by
  nontriviality R
  have reflected := congrArg (Polynomial.reflect (Fintype.card n))
    (M.reverse_charpoly.trans h)
  unfold Polynomial.reverse at reflected
  rw [Matrix.charpoly_natDegree_eq_dim] at reflected
  simpa [Polynomial.reflect_sub, Polynomial.reflect_one,
    Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hm] using reflected

end Reflection
open Polynomial

namespace NonSquare

variable {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R]

private theorem factorDegrees {p q : R[X]} {k : R} (hk : k ≠ 0) {n : ℕ}
    (h : p * q = C k * X ^ n) :
    p.natDegree = p.natTrailingDegree ∧ q.natDegree = q.natTrailingDegree := by
  have hn : C k * (X : R[X]) ^ n ≠ 0 := by
    exact mul_ne_zero (C_ne_zero.mpr hk) (pow_ne_zero _ X_ne_zero)
  have hp : p ≠ 0 := by
    intro hp
    apply hn
    rw [← h, hp, zero_mul]
  have hq : q ≠ 0 := by
    intro hq
    apply hn
    rw [← h, hq, mul_zero]
  have hd : p.natDegree + q.natDegree = n := by
    rw [← natDegree_mul hp hq, h, natDegree_C_mul_X_pow _ _ hk]
  have ht : p.natTrailingDegree + q.natTrailingDegree = n := by
    rw [← natTrailingDegree_mul hp hq, h, C_mul_X_pow_eq_monomial,
      natTrailingDegree_monomial hk]
  have hp_le := natTrailingDegree_le_natDegree p
  have hq_le := natTrailingDegree_le_natDegree q
  exact ⟨by omega, by omega⟩

omit [Nontrivial R] in
theorem squareSubConst (h2 : (2 : R) ≠ 0) {q : R[X]} (hq : 0 < q.natDegree)
    {k : R} (hk : k ≠ 0) : ¬ ∃ p : R[X], q * q - C k = p * p := by
  rintro ⟨p, hp⟩
  have h : (q - p) * (q + p) = C k := by linear_combination hp
  have hnon : (q - p) * (q + p) ≠ 0 := h ▸ C_ne_zero.mpr hk
  have hm := natDegree_mul (left_ne_zero_of_mul hnon) (right_ne_zero_of_mul hnon)
  rw [h, natDegree_C] at hm
  have hpos : (C (2 : R) * q).natDegree ≤ 0 := by
    have e : C (2 : R) * q = (q - p) + (q + p) := by
      simp only [map_ofNat]
      ring
    rw [e]
    exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  rw [natDegree_C_mul h2] at hpos
  omega

theorem squareSubHighMonomial (h2 : (2 : R) ≠ 0) {q : R[X]}
    (hq : q.coeff 0 ≠ 0) {k : R} (hk : k ≠ 0) {n : ℕ} (hn : q.natDegree < n) :
    ¬ ∃ p : R[X], q * q - C k * X ^ n = p * p := by
  rintro ⟨p, hp⟩
  let a := q - p
  let b := q + p
  have h : a * b = C k * X ^ n := by
    dsimp [a, b]
    linear_combination hp
  have ha : a ≠ 0 := by
    intro za
    have nz : C k * (X : R[X]) ^ n ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hk) (pow_ne_zero _ X_ne_zero)
    apply nz
    rw [← h, za, zero_mul]
  have hb : b ≠ 0 := by
    intro zb
    have nz : C k * (X : R[X]) ^ n ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hk) (pow_ne_zero _ X_ne_zero)
    apply nz
    rw [← h, zb, mul_zero]
  have d := factorDegrees hk h
  have s : a.natDegree + b.natDegree = n := by
    rw [← natDegree_mul ha hb, h, natDegree_C_mul_X_pow _ _ hk]
  have equal : a + b = C (2 : R) * q := by
    dsimp [a, b]
    simp only [map_ofNat]
    ring
  have c : a.coeff 0 ≠ 0 ∨ b.coeff 0 ≠ 0 := by
    by_contra! hzero
    have e : (a + b).coeff 0 = 0 := by simp [hzero.1, hzero.2]
    rw [equal, coeff_C_mul] at e
    exact mul_ne_zero h2 hq e
  rcases c with ca | cb
  · have ad : a.natDegree = 0 := d.1.trans (natTrailingDegree_eq_zero.mpr (Or.inr ca))
    have bs : b = C (2 : R) * q - a := by rw [← equal]; ring
    have bd : b.natDegree ≤ q.natDegree := by
      rw [bs]
      exact (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C_mul h2]) (by omega))
    omega
  · have bd : b.natDegree = 0 := d.2.trans (natTrailingDegree_eq_zero.mpr (Or.inr cb))
    have aa : a = C (2 : R) * q - b := by rw [← equal]; ring
    have ad : a.natDegree ≤ q.natDegree := by
      rw [aa]
      exact (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C_mul h2]) (by omega))
    omega

theorem binomial (h2 : (2 : R) ≠ 0) {c k : R} (hc : c ≠ 0) (hk : k ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    ¬ ∃ p : R[X], C c + C k * X ^ n = p * p := by
  rintro ⟨p, hp⟩
  have e : p.coeff 0 * p.coeff 0 = c := by
    have h := congrArg (fun p : R[X] => p.coeff 0) hp
    simpa [coeff_mul, hn.ne', Nat.ne_of_lt hn] using h.symm
  have nz : p.coeff 0 ≠ 0 := by
    intro z
    apply hc
    simpa [z] using e.symm
  apply squareSubHighMonomial h2 (q := C (p.coeff 0)) (by simpa using nz)
    (k := -k) (neg_ne_zero.mpr hk) (by simpa using hn)
  refine ⟨p, ?_⟩
  rw [← map_mul, e, map_neg, neg_mul, sub_neg_eq_add, hp]

theorem powMul (p : R[X]) (hp : p.coeff 0 ≠ 0)
    (hn : ¬ ∃ q : R[X], p = q * q) (m : ℕ) :
    ¬ ∃ q : R[X], X ^ m * p = q * q := by
  rintro ⟨q, hq⟩
  have pn : p ≠ 0 := by
    intro h
    apply hp
    simp [h]
  have qn : q ≠ 0 := by
    intro z
    apply mul_ne_zero (pow_ne_zero m X_ne_zero) pn
    rw [hq, z, zero_mul]
  have ord : m = q.natTrailingDegree + q.natTrailingDegree := by
    rw [← natTrailingDegree_mul qn qn, ← hq, mul_comm, natTrailingDegree_mul_X_pow pn,
      natTrailingDegree_eq_zero.mpr (Or.inr hp), zero_add]
  have hdiv : (X : R[X]) ^ q.natTrailingDegree ∣ q :=
    X_pow_dvd_iff.mpr (fun _ hv => coeff_eq_zero_of_lt_natTrailingDegree hv)
  obtain ⟨w, hw⟩ := hdiv
  apply hn
  refine ⟨w, ?_⟩
  have h : X ^ m * p = X ^ m * (w * w) := calc
    X ^ m * p = q * q := hq
    _ = X ^ m * (w * w) := by
      rw [hw, ord, pow_add]
      ring
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h

set_option maxHeartbeats 1500000 in
theorem quartics (h2 : (2 : R) ≠ 0) (A : R) {K : R} (hK : K ≠ 0) :
    (¬ ∃ p : R[X], (X ^ 2 - C A) ^ 2 - C K = p * p) ∧
    (¬ ∃ p : R[X], (1 - C A * X ^ 2) ^ 2 - C K * X ^ 4 = p * p) := by
  constructor
  · have hq : 0 < (((X : R[X]) ^ 2) - C A).natDegree := by
      rw [natDegree_X_pow_sub_C]
      decide
    simpa only [pow_two] using (squareSubConst h2 hq hK)
  · have hq : ((1 : R[X]) - C A * X ^ 2).coeff 0 ≠ 0 := by
      simp [coeff_X_pow]
    have hdeg : ((1 : R[X]) - C A * X ^ 2).natDegree ≤ 2 := by
      exact (natDegree_sub_le _ _).trans (max_le
        (by rw [natDegree_one]; decide) (natDegree_C_mul_X_pow_le A 2))
    have hdeg' := hdeg.trans_lt (show 2 < 4 by decide)
    simpa only [pow_two] using (squareSubHighMonomial h2 hq hK hdeg')

set_option maxHeartbeats 1500000 in
theorem paths (h2 : (2 : R) ≠ 0) {K : R} (hK : K ≠ 0) (r s : ℕ) :
    (¬ ∃ p : R[X], X ^ (2 * (r + s + 3)) - C K * X ^ (r + s + 2) = p * p) ∧
    (¬ ∃ p : R[X], 1 - C K * X ^ (r + s + 4) = p * p) := by
  have hforward : ¬ ∃ p : R[X], X ^ (r+s+4) - C K = p * p := by
    have h := binomial h2 (c := -K) (k := 1) (neg_ne_zero.mpr hK)
      one_ne_zero (n := r+s+4) (by omega)
    simpa [sub_eq_add_neg, add_comm] using h
  have hcoef : ((X : R[X]) ^ (r+s+4) - C K).coeff 0 ≠ 0 := by
    have en : r+s+4 ≠ 0 := by omega
    simpa [en] using neg_ne_zero.mpr hK
  constructor
  · have e : (X : R[X]) ^ (2 * (r + s + 3)) - C K * X ^ (r+s+2) =
        X ^ (r+s+2) * (X ^ (r+s+4) - C K) := by
      have ex : 2 * (r+s+3) = (r+s+2)+(r+s+4) := by omega
      rw [ex, pow_add, mul_sub, mul_comm (C K)]
    rw [e]
    exact powMul _ hcoef hforward _
  · have h := binomial h2 (c := 1) (k := -K) one_ne_zero
      (neg_ne_zero.mpr hK) (n := r+s+4) (by omega)
    simpa [sub_eq_add_neg] using h

end NonSquare

namespace NonSquare

variable {R : Type*} [CommRing R]

private theorem fourNeZero [NoZeroDivisors R] (h2 : (2 : R) ≠ 0) : (4 : R) ≠ 0 := by
  simpa only [show (2 : R) * 2 = 4 by norm_num] using (mul_ne_zero h2 h2)

theorem quarticsOfAssumptions (a b c d : R)
    (hnd : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    (h2 : (2 : R) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (¬ ∃ p : R[X], (X ^ 2 - C (a*d+b*c)) ^ 2 - C ((4 : R)*a*b*c*d) = p * p) ∧
    (¬ ∃ p : R[X], (1 - C (a*d+b*c) * X ^ 2) ^ 2 -
      C ((4 : R)*a*b*c*d) * X ^ 4 = p * p) := by
  let : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
  let : NoZeroDivisors R := ⟨hnd _ _⟩
  exact quartics h2 _ (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (fourNeZero h2) ha) hb) hc) hd)

theorem pathsOfAssumptions (r s : ℕ) {W : R}
    (hnd : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    (h2 : (2 : R) ≠ 0) (hW : W ≠ 0) :
    (¬ ∃ p : R[X], X ^ (2 * (r + s + 3)) -
      C ((4 : R) * W) * X ^ (r + s + 2) = p * p) ∧
    (¬ ∃ p : R[X], 1 - C ((4 : R) * W) * X ^ (r + s + 4) = p * p) := by
  let : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
  let : NoZeroDivisors R := ⟨hnd _ _⟩
  exact paths h2 (mul_ne_zero (fourNeZero h2) hW) r s

end NonSquare


namespace Paths

open scoped BigOperators
open Matrix

private theorem det_eliminate {R K : Type} [CommRing R] [Fintype K] [DecidableEq K]
    (U : Matrix (Fin 2) K R) (V F : Matrix K (Fin 2) R) (D : Matrix K K R)
    (hD : Matrix.det (1 - D) = 1) (hF : (1 - D) * F = V) :
    Matrix.det (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) (-U) (-V) (1 - D)) =
      Matrix.det (1 - U * F) := by
  let A := Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) (-U) (-V) (1 - D)
  let E := Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R)
    (0 : Matrix (Fin 2) K R) F (1 : Matrix K K R)
  have he : E.det = 1 := by simp [E]
  have hm : A * E = Matrix.fromBlocks (1 - U * F) (-U) 0 (1 - D) := by
    have hF' : (1 + -D) * F = V := by simpa [sub_eq_add_neg] using hF
    simp [A, E, Matrix.fromBlocks_multiply, hF', sub_eq_add_neg]
  calc
    A.det = (A * E).det := by rw [Matrix.det_mul, he, mul_one]
    _ = Matrix.det (1 - U * F) := by rw [hm, Matrix.det_fromBlocks_zero₂₁, hD, mul_one]

private theorem det_acyclic {R K : Type} [CommRing R] [Fintype K] [DecidableEq K]
    (D : Matrix K K R) (height : K → ℕ)
    (h : ∀ i j, height j ≤ height i → D i j = 0) : Matrix.det (1 - D) = 1 := by
  have hb : (1 - D).BlockTriangular height := by
    intro i j hj
    have hij : i ≠ j := by intro eq; subst j; omega
    simp [Matrix.sub_apply, hij, h i j hj.le]
  rw [hb.det]
  refine Finset.prod_eq_one fun v hv => ?_
  have hB : (1 - D).toSquareBlock height v = 1 := by
    ext i j
    have hij : height j.val ≤ height i.val := by rw [i.property, j.property]
    change (1 - D : Matrix K K R) i.val j.val = (1 : Matrix _ _ R) i j
    rw [Matrix.sub_apply, h _ _ hij, sub_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases eq : i = j
    · simp [eq]
    · have hne : i.val ≠ j.val := fun h => eq (Subtype.ext h)
      simp [eq, hne]
  rw [hB, Matrix.det_one]

abbrev PairPath (n : ℕ) := Bool × Fin (n + 1)

def chainStep {R : Type} [CommRing R] {n : ℕ}
    (w : Bool → ℕ → R) : Matrix (PairPath n) (PairPath n) R :=
  Matrix.of fun i j =>
    if i.1 = j.1 ∧ j.2.val = i.2.val + 1 then w i.1 (i.2.val + 1) else 0

def chainExit {R : Type} [CommRing R] {n : ℕ}
    (w : Bool → ℕ → R) (dst : Fin 2) : Matrix (PairPath n) (Fin 2) R :=
  Matrix.of fun i j => if i.2.val = n ∧ j = dst then w i.1 (n + 1) else 0

def chainFill {R : Type} [CommRing R] {n : ℕ}
    (w : Bool → ℕ → R) (dst : Fin 2) : Matrix (PairPath n) (Fin 2) R :=
  Matrix.of fun i j =>
    if j = dst then ∏ k ∈ Finset.Ico (i.2.val + 1) (n + 2), w i.1 k else 0

private theorem chain_rec {R : Type} [CommRing R] {n : ℕ}
    (w : Bool → ℕ → R) (dst : Fin 2) :
    chainStep (n := n) w * chainFill w dst + chainExit w dst = chainFill w dst := by
  ext i j
  have hi := i.2.isLt
  by_cases hn : i.2.val = n
  · have hz : (chainStep (n := n) w * chainFill (n := n) w dst : Matrix (PairPath n) (Fin 2) R) i j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx := x.2.isLt
      have hne : x.2.val ≠ i.2.val + 1 := by omega
      simp [chainStep, hne]
    rw [Matrix.add_apply, hz, zero_add]
    simp [chainExit, chainFill, hn]
  · have hs : i.2.val + 1 < n + 1 := by omega
    let x : PairPath n := (i.1, ⟨i.2.val + 1, hs⟩)
    have hprod :
        (chainStep (n := n) w * chainFill (n := n) w dst : Matrix (PairPath n) (Fin 2) R) i j =
          w i.1 (i.2.val + 1) * chainFill w dst x j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · simp [chainStep, x]
      · intro y _ hne
        have ha : ¬ (i.1 = y.1 ∧ y.2.val = i.2.val + 1) := by
          intro h
          apply hne
          exact Prod.ext h.1.symm (Fin.ext h.2)
        simp [chainStep, ha]
      · simp
    rw [Matrix.add_apply, hprod]
    simp only [chainExit, Matrix.of_apply, hn, false_and, ite_false, add_zero, chainFill]
    by_cases hj : j = dst
    · simp only [hj, ↓reduceIte]
      change _ * (∏ k ∈ Finset.Ico (i.2.val + 1 + 1) (n + 2), w i.1 k) = _
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : i.2.val + 1 < n + 2)]
    · simp [hj]

private theorem chain_mass {R : Type} [CommRing R] {n : ℕ}
    (w : Bool → ℕ → R) (dst j : Fin 2) :
    (∑ a : PairPath n, (if a.2.val = 0 then w a.1 0 else 0) * chainFill w dst a j) =
      if j = dst then (∏ k ∈ Finset.range (n + 2), w false k) +
        (∏ k ∈ Finset.range (n + 2), w true k) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have norm (b : Bool) :
      (∑ i : Fin (n + 1), (if i.val = 0 then w b 0 else 0) * chainFill w dst (b, i) j) =
        if j = dst then ∏ k ∈ Finset.range (n + 2), w b k else 0 := by
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · by_cases hj : j = dst
      · simp only [hj, Fin.val_zero, ↓reduceIte, chainFill, Matrix.of_apply, zero_add]
        rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < n + 2)]
      · simp [chainFill, hj]
    · intro i _ hne
      have he : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [he]
    · simp
  rw [norm, norm]
  by_cases hj : j = dst <;> simp [hj, add_comm]

abbrev Interior (r s : ℕ) := PairPath r ⊕ PairPath s

def height {r s : ℕ} : Interior r s → ℕ
  | .inl x => x.2.val
  | .inr x => x.2.val

def chainU {R : Type} [CommRing R] {r s : ℕ}
    (w v : Bool → ℕ → R) : Matrix (Fin 2) (Interior r s) R :=
  Matrix.of fun j i => match i with
    | .inl x => if j = 0 ∧ x.2.val = 0 then w x.1 0 else 0
    | .inr x => if j = 1 ∧ x.2.val = 0 then v x.1 0 else 0

def chainV {R : Type} [CommRing R] {r s : ℕ}
    (w v : Bool → ℕ → R) : Matrix (Interior r s) (Fin 2) R :=
  Matrix.of fun i j => match i with
    | .inl x => chainExit w 1 x j
    | .inr x => chainExit v 0 x j

def chainF {R : Type} [CommRing R] {r s : ℕ}
    (w v : Bool → ℕ → R) : Matrix (Interior r s) (Fin 2) R :=
  Matrix.of fun i j => match i with
    | .inl x => chainFill w 1 x j
    | .inr x => chainFill v 0 x j

def chainD {R : Type} [CommRing R] {r s : ℕ}
    (w v : Bool → ℕ → R) : Matrix (Interior r s) (Interior r s) R :=
  Matrix.fromBlocks (chainStep w) 0 0 (chainStep v)

theorem det_two_paired_paths {R : Type} [CommRing R] (r s : ℕ)
    (w v : Bool → ℕ → R) :
    Matrix.det (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R)
      (-chainU (r := r) (s := s) w v) (-chainV w v) (1 - chainD w v)) =
      1 - ((∏ k ∈ Finset.range (r + 2), w false k) + (∏ k ∈ Finset.range (r + 2), w true k)) *
          ((∏ k ∈ Finset.range (s + 2), v false k) + (∏ k ∈ Finset.range (s + 2), v true k)) := by
  have hd : (1 - chainD (r := r) (s := s) w v).det = 1 := by
    apply det_acyclic _ height
    intro i j h
    cases i <;> cases j <;> simp [height] at h <;> simp [chainD, chainStep] <;> omega
  have hf : (1 - chainD (r := r) (s := s) w v) * chainF (r := r) (s := s) w v = chainV (r := r) (s := s) w v := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]
    symm
    ext i j
    cases i with
    | inl i =>
      have h := congrFun (congrFun (chain_rec (n := r) w 1) i) j
      simpa [chainD, chainF, chainV, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, add_comm] using h
    | inr i =>
      have h := congrFun (congrFun (chain_rec (n := s) v 0) i) j
      simpa [chainD, chainF, chainV, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, add_comm] using h
  rw [det_eliminate _ _ _ _ hd hf, Matrix.det_fin_two]
  have hu (j : Fin 2) :
      (chainU (r := r) (s := s) w v * chainF w v : Matrix (Fin 2) (Fin 2) R) 0 j =
        if j = 1 then (∏ k ∈ Finset.range (r + 2), w false k) +
          (∏ k ∈ Finset.range (r + 2), w true k) else 0 := by
    simpa [chainU, chainF, Matrix.mul_apply, Fintype.sum_sum_type] using chain_mass (n := r) w 1 j
  have hv (j : Fin 2) :
      (chainU (r := r) (s := s) w v * chainF w v : Matrix (Fin 2) (Fin 2) R) 1 j =
        if j = 0 then (∏ k ∈ Finset.range (s + 2), v false k) +
          (∏ k ∈ Finset.range (s + 2), v true k) else 0 := by
    simpa [chainU, chainF, Matrix.mul_apply, Fintype.sum_sum_type] using chain_mass (n := s) v 0 j
  simp [Matrix.sub_apply, hu, hv]
  ring



noncomputable def scaledSteps {R : Type} [CommRing R] (n : ℕ) (w : ℕ → R)
    (b : Bool) (k : ℕ) : Polynomial R :=
  Polynomial.X * Polynomial.C (if b then w (n + 1 - k) else w k)

private theorem scaled_mass {R : Type} [CommRing R] (n : ℕ) (w : ℕ → R) (b : Bool) :
    (∏ k ∈ Finset.range (n + 2), scaledSteps n w b k) =
      (Polynomial.X : Polynomial R) ^ (n + 2) *
        Polynomial.C (∏ k ∈ Finset.range (n + 2), w k) := by
  have forward : (∏ k ∈ Finset.range (n + 2), (Polynomial.X : Polynomial R) * Polynomial.C (w k)) =
      (Polynomial.X : Polynomial R) ^ (n + 2) * Polynomial.C (∏ k ∈ Finset.range (n + 2), w k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, map_prod]
  cases b
  · exact forward
  · have hs : n + 2 - 1 = n + 1 := by omega
    simpa only [scaledSteps, Bool.true_eq, ↓reduceIte, ← forward, ← hs] using
      Finset.prod_range_reflect (fun k => (Polynomial.X : Polynomial R) * Polynomial.C (w k)) (n + 2)

theorem det_scaled_paths {R : Type} [CommRing R] (r s : ℕ) (w v : ℕ → R) :
    Matrix.det (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) (Polynomial R))
      (-chainU (r := r) (s := s) (scaledSteps r w) (scaledSteps s v))
      (-chainV (scaledSteps r w) (scaledSteps s v))
      (1 - chainD (scaledSteps r w) (scaledSteps s v))) =
      1 - Polynomial.C ((4 : R) * ((∏ k ∈ Finset.range (r + 2), w k) *
          (∏ k ∈ Finset.range (s + 2), v k))) *
            (Polynomial.X : Polynomial R) ^ (r + s + 4) := by
  rw [det_two_paired_paths]
  simp only [scaled_mass, Polynomial.C_mul, Polynomial.C_ofNat]
  rw [show r + s + 4 = (r + 2) + (s + 2) by omega, pow_add]
  norm_num
  ring



theorem rev_of_scaled_blocks {R K : Type} [CommRing R] [Fintype K] [DecidableEq K]
    (r s : ℕ) (w v : ℕ → R) (e : Fin 2 ⊕ Interior r s ≃ K)
    (M : Matrix K K (Polynomial R))
    (h : M.submatrix e e = Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) (Polynomial R))
      (chainU (r := r) (s := s) (scaledSteps r w) (scaledSteps s v))
      (chainV (scaledSteps r w) (scaledSteps s v))
      (chainD (scaledSteps r w) (scaledSteps s v))) :
    Matrix.det (1 - M) =
      1 - Polynomial.C ((4 : R) * ((∏ k ∈ Finset.range (r + 2), w k) *
          (∏ k ∈ Finset.range (s + 2), v k))) *
            (Polynomial.X : Polynomial R) ^ (r + s + 4) := by
  rw [← Matrix.det_submatrix_equiv_self e (1 - M)]
  have he : (1 - M).submatrix e e =
      (1 : Matrix K K (Polynomial R)).submatrix e e - M.submatrix e e := rfl
  rw [he, Matrix.submatrix_one_equiv e, h]
  let U := chainU (r := r) (s := s) (scaledSteps r w) (scaledSteps s v)
  let V := chainV (r := r) (s := s) (scaledSteps r w) (scaledSteps s v)
  let D := chainD (r := r) (s := s) (scaledSteps r w) (scaledSteps s v)
  change (1 - Matrix.fromBlocks 0 U V D).det = _
  have split : 1 - Matrix.fromBlocks 0 U V D = Matrix.fromBlocks 1 (-U) (-V) (1 - D) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.sub_apply, Matrix.one_apply]
  rw [split]
  exact det_scaled_paths r s w v

abbrev Ordered (r s : ℕ) := Fin 2 ⊕ Interior r s
abbrev Posted (r s : ℕ) := Fin (r + s + 3) ⊕ Fin (r + s + 3)

def vert (r s : ℕ) : Ordered r s → Posted r s
  | .inl a => if a = 0 then .inl 0 else .inr 0
  | .inr (.inl (false, i)) => .inl ⟨i.val + 1, by have := i.isLt; omega⟩
  | .inr (.inl (true, i)) => .inr ⟨r + 1 - i.val, by omega⟩
  | .inr (.inr (false, i)) => .inl ⟨r + 2 + i.val, by have := i.isLt; omega⟩
  | .inr (.inr (true, i)) => .inr ⟨r + s + 2 - i.val, by omega⟩

private def vertInv (r s : ℕ) : Posted r s → Ordered r s
  | .inl a =>
    if h : a.val = 0 then .inl 0
    else if h' : a.val ≤ r + 1 then
      .inr (.inl (false, ⟨a.val - 1, by omega⟩))
    else .inr (.inr (false, ⟨a.val - (r + 2), by have := a.isLt; omega⟩))
  | .inr a =>
    if h : a.val = 0 then .inl 1
    else if h' : a.val ≤ r + 1 then
      .inr (.inl (true, ⟨r + 1 - a.val, by omega⟩))
    else .inr (.inr (true, ⟨r + s + 2 - a.val, by have := a.isLt; omega⟩))

def vertEquiv (r s : ℕ) : Ordered r s ≃ Posted r s where
  toFun := vert r s
  invFun := vertInv r s
  left_inv := by
    rintro (a | ⟨⟨b, i⟩ | ⟨b, i⟩⟩)
    · fin_cases a <;> simp [vert, vertInv]
    · have h := i.isLt
      cases b
      · have hb : i.val + 1 ≤ r + 1 := by omega
        simp [vert, vertInv, hb]
      · have ha : r + 1 - i.val ≠ 0 := by omega
        have hb : r + 1 - i.val ≤ r + 1 := by omega
        simp [vert, vertInv, ha, hb, Fin.ext_iff]
        omega
    · have h := i.isLt
      cases b
      · have ha : r + 2 + i.val ≠ 0 := by omega
        have hb : ¬r + 2 + i.val ≤ r + 1 := by omega
        simp [vert, vertInv, ha, hb]
      · have ha : r + s + 2 - i.val ≠ 0 := by omega
        have hb : ¬r + s + 2 - i.val ≤ r + 1 := by omega
        simp [vert, vertInv, ha, hb, Fin.ext_iff]
        omega
  right_inv := by
    rintro (a | a)
    · have ha := a.isLt
      simp only [vertInv]
      split
      · rename_i h
        have he : a = 0 := Fin.ext h
        simp [vert, he]
      · split
        · simp [vert, Fin.ext_iff]; omega
        · simp [vert, Fin.ext_iff]; omega
    · have ha := a.isLt
      simp only [vertInv]
      split
      · rename_i h
        have he : a = 0 := Fin.ext h
        simp [vert, he]
      · split
        · simp [vert, Fin.ext_iff]; omega
        · simp [vert, Fin.ext_iff]; omega

def postedB {R : Type} [CommRing R] (r s : ℕ) (w1 w2 : ℕ → R) :
    Matrix (Posted r s) (Posted r s) R :=
  let P : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if i.val < r + 1 ∧ j.val = i.val + 1 then w1 i.val
      else if r + 2 ≤ i.val ∧ i.val < r + s + 2 ∧ j.val = i.val + 1 then w2 (i.val - (r + 1))
      else if i.val = r + s + 2 ∧ j.val = 0 then w2 (s + 1)
      else 0)
  let Q : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if (i.val = 0 ∧ j.val = r + 1) ∨ (i.val = r + 1 ∧ j.val = 0) then w1 (r + 1)
      else 0)
  let S : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if (i.val = 0 ∧ j.val = r + 2) ∨ (i.val = r + 2 ∧ j.val = 0) then w2 0
      else 0)
  Matrix.fromBlocks P Q S P.transpose

def pairedWeight {R : Type} (n : ℕ) (w : ℕ → R) (b : Bool) (k : ℕ) : R :=
  if b then w (n + 1 - k) else w k

set_option maxHeartbeats 0 in
theorem posted_eq_blocks {R : Type} [CommRing R] (r s : ℕ) (w1 w2 : ℕ → R) :
    (postedB r s w1 w2).submatrix (vert r s) (vert r s) =
      Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) R)
        (chainU (r := r) (s := s) (pairedWeight r w1) (pairedWeight s w2))
        (chainV (pairedWeight r w1) (pairedWeight s w2))
        (chainD (pairedWeight r w1) (pairedWeight s w2)) := by
  apply Matrix.ext
  rintro (e | (⟨b,i⟩ | ⟨b,i⟩)) (f | (⟨c,j⟩ | ⟨c,j⟩))
  all_goals try fin_cases e
  all_goals try fin_cases f
  all_goals try cases b
  all_goals try cases c
  all_goals try have hi := i.isLt
  all_goals try have hj := j.isLt
  all_goals
    simp [postedB, vert, Matrix.submatrix_apply, chainU, chainV, chainD, chainStep,
      chainExit, pairedWeight, Function.swap]
  all_goals try split_ifs
  all_goals try rfl
  all_goals try intro
  all_goals try intro
  all_goals try simp only [Fin.ext_iff, Fin.val_zero, Fin.lt_def] at *
  all_goals try omega
  all_goals first | congr 1 <;> omega | done


private theorem scale_postedB {R : Type} [CommRing R] (r s : ℕ) (w1 w2 : ℕ → R) :
    (Polynomial.X : Polynomial R) • (postedB r s w1 w2).map Polynomial.C =
      postedB r s (fun k => Polynomial.X * Polynomial.C (w1 k))
        (fun k => Polynomial.X * Polynomial.C (w2 k)) := by
  ext i j
  cases i <;> cases j <;>
    simp only [postedB, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.of_apply] <;>
    split_ifs <;> simp

private theorem scale_pair {R : Type} [CommRing R] (n : ℕ) (w : ℕ → R) :
    pairedWeight n (fun k => (Polynomial.X : Polynomial R) * Polynomial.C (w k)) =
      scaledSteps n w := by
  funext b k
  cases b <;> rfl

theorem rev_posted_paths {R : Type} [CommRing R] (r s : ℕ) (w1 w2 : ℕ → R) :
    Matrix.det ((1 : Matrix (Posted r s) (Posted r s) (Polynomial R)) -
      (Polynomial.X : Polynomial R) • (postedB r s w1 w2).map Polynomial.C) =
      1 - Polynomial.C ((4 : R) * ((∏ k ∈ Finset.range (r + 2), w1 k) *
          (∏ k ∈ Finset.range (s + 2), w2 k))) *
            (Polynomial.X : Polynomial R) ^ (r + s + 4) := by
  apply rev_of_scaled_blocks r s w1 w2 (vertEquiv r s)
  rw [scale_postedB]
  change (postedB r s _ _).submatrix (vert r s) (vert r s) = _
  rw [posted_eq_blocks, scale_pair, scale_pair]

theorem pathReverse {R : Type} [CommRing R] (r s : ℕ) (w1 w2 : ℕ → R) :
    (postedB r s w1 w2).charpolyRev =
      1 - Polynomial.C ((4 : R) * ((∏ k ∈ Finset.range (r + 2), w1 k) *
        (∏ k ∈ Finset.range (s + 2), w2 k))) * Polynomial.X^(r+s+4) := by
  exact rev_posted_paths r s w1 w2

theorem pathOrdinary {R : Type} [CommRing R] (r s : ℕ) (w1 w2 : ℕ → R)
    (h : (postedB r s w1 w2).charpolyRev =
      1 - Polynomial.C ((4 : R) * ((∏ k ∈ Finset.range (r + 2), w1 k) *
        (∏ k ∈ Finset.range (s + 2), w2 k))) * Polynomial.X^(r+s+4)) :
    (postedB r s w1 w2).charpoly =
      Polynomial.X ^ (2 * (r + s + 3)) -
      Polynomial.C ((4 : R) * ((∏ k ∈ Finset.range (r + 2), w1 k) *
        (∏ k ∈ Finset.range (s + 2), w2 k))) * Polynomial.X^(r+s+2) := by
  have dimension : Fintype.card (Posted r s) = 2 * (r + s + 3) := by
    simp [Fintype.card_sum, two_mul]
  have bounded : r + s + 4 ≤ Fintype.card (Posted r s) := by
    rw [dimension]
    omega
  have e := PEqualNP.Outside.L_lib_7368.Reflection.ordinaryOfReverse
    (postedB r s w1 w2) _ _ bounded h
  have exponent : 2 * (r + s + 3) - (r + s + 4) = r + s + 2 := by omega
  simpa only [dimension, exponent] using e

end Paths

end PEqualNP.Outside.L_lib_7368

theorem PEqualNP.Outside.L_lib_7368 : (∀ (R : Type) [CommRing R] (a b c d : R),
  let P : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of (fun (i j : Fin 2) =>
      if i.val = 0 ∧ j.val = 1 then a
      else if i.val = 1 ∧ j.val = 0 then d
      else 0)
  let Q : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of (fun (i j : Fin 2) => if i.val ≠ j.val then b else 0)
  let S : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of (fun (i j : Fin 2) => if i.val ≠ j.val then c else 0)
  let A4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
    Matrix.fromBlocks P Q S (Matrix.transpose P)
  let revA4 : Polynomial R :=
    Matrix.det
      ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Polynomial R)) -
        ((Polynomial.X : Polynomial R) • Matrix.map A4 (fun x => Polynomial.C x)))
  Matrix.charpoly A4 =
    ((Polynomial.X : Polynomial R) ^ 2 - Polynomial.C (a * d + b * c)) ^ 2 -
      Polynomial.C ((4 : R) * a * b * c * d) ∧
  revA4 =
    ((1 : Polynomial R) -
      Polynomial.C (a * d + b * c) * (Polynomial.X : Polynomial R) ^ 2) ^ 2 -
      Polynomial.C ((4 : R) * a * b * c * d) * (Polynomial.X : Polynomial R) ^ 4 ∧
  ((∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) →
    (2 : R) ≠ 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    (¬ ∃ p : Polynomial R, Matrix.charpoly A4 = p * p) ∧
    (¬ ∃ q : Polynomial R, revA4 = q * q))) ∧
(∀ (R : Type) [CommRing R] (r s : ℕ) (w1 w2 : ℕ → R),
  let P : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if i.val < r + 1 ∧ j.val = i.val + 1 then w1 i.val
      else if r + 2 ≤ i.val ∧ i.val < r + s + 2 ∧ j.val = i.val + 1 then w2 (i.val - (r + 1))
      else if i.val = r + s + 2 ∧ j.val = 0 then w2 (s + 1)
      else 0)
  let Q : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if (i.val = 0 ∧ j.val = r + 1) ∨ (i.val = r + 1 ∧ j.val = 0) then w1 (r + 1)
      else 0)
  let S : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if (i.val = 0 ∧ j.val = r + 2) ∨ (i.val = r + 2 ∧ j.val = 0) then w2 0
      else 0)
  let B : Matrix (Fin (r + s + 3) ⊕ Fin (r + s + 3)) (Fin (r + s + 3) ⊕ Fin (r + s + 3)) R :=
    Matrix.fromBlocks P Q S (Matrix.transpose P)
  let W : R :=
    (Finset.prod (Finset.range (r + 2)) w1) * (Finset.prod (Finset.range (s + 2)) w2)
  let revB : Polynomial R :=
    Matrix.det
      ((1 : Matrix (Fin (r + s + 3) ⊕ Fin (r + s + 3))
          (Fin (r + s + 3) ⊕ Fin (r + s + 3)) (Polynomial R)) -
        ((Polynomial.X : Polynomial R) • Matrix.map B (fun x => Polynomial.C x)))
  Matrix.charpoly B =
    (Polynomial.X : Polynomial R) ^ (2 * (r + s + 3)) -
      Polynomial.C ((4 : R) * W) * (Polynomial.X : Polynomial R) ^ (r + s + 2) ∧
  revB =
    (1 : Polynomial R) -
      Polynomial.C ((4 : R) * W) * (Polynomial.X : Polynomial R) ^ (r + s + 4) ∧
  ((∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) →
    (2 : R) ≠ 0 → W ≠ 0 →
    (¬ ∃ p : Polynomial R, Matrix.charpoly B = p * p) ∧
    (¬ ∃ q : Polynomial R, revB = q * q))) := by
  constructor
  · intro R _ a b c d
    have hc := PEqualNP.Outside.L_lib_7368.FiniteCase.finiteOrdinary a b c d
    have hr := PEqualNP.Outside.L_lib_7368.FiniteCase.finiteReverse a b c d
    refine ⟨hc, hr, ?_⟩
    intro hnd htwo ha hb hcc hd
    change (¬ ∃ p : Polynomial R, (PEqualNP.Outside.L_lib_7368.FiniteCase.entry a b c d).charpoly = p * p) ∧
      (¬ ∃ q : Polynomial R,
        Matrix.det ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Polynomial R)) -
          (Polynomial.X : Polynomial R) • (PEqualNP.Outside.L_lib_7368.FiniteCase.entry a b c d).map
            (fun x => Polynomial.C x)) = q * q)
    rw [hc, hr]
    exact PEqualNP.Outside.L_lib_7368.NonSquare.quarticsOfAssumptions a b c d hnd htwo ha hb hcc hd
  · intro R _ r s w1 w2
    have hr := PEqualNP.Outside.L_lib_7368.Paths.pathReverse r s w1 w2
    have hc := PEqualNP.Outside.L_lib_7368.Paths.pathOrdinary r s w1 w2 hr
    refine ⟨hc, hr, ?_⟩
    intro hnd htwo hW
    change (¬ ∃ p : Polynomial R, (PEqualNP.Outside.L_lib_7368.Paths.postedB r s w1 w2).charpoly = p * p) ∧
      (¬ ∃ q : Polynomial R, (PEqualNP.Outside.L_lib_7368.Paths.postedB r s w1 w2).charpolyRev = q * q)
    rw [hc, hr]
    exact PEqualNP.Outside.L_lib_7368.NonSquare.pathsOfAssumptions r s hnd htwo hW
