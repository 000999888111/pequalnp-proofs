import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_7362_aux

def colorL {K : Type} [Field K] (a : Fin 3) : K :=
  if a = 1 then 0 else 1

def colorR {K : Type} [Field K] (a : Fin 3) : K :=
  if a = 0 then 0 else 1

theorem edge_eq_delta {K : Type} [Field K] (h₂ : (2 : K) = 0) (ω : K)
    (hω : ω * ω + ω + 1 = 0) (a b : Fin 3) :
    let chi (c : Fin 3) : K :=
      if c = (0 : Fin 3) then (1 : K) else if c = (1 : Fin 3) then ω else ω * ω
    let edgeInd (a b : K) : K :=
      a * a * b * b * (a * a + a * b + b * b)
    edgeInd (chi a) (chi b) = if a = b then (1 : K) else 0 := by
  intro chi edgeInd
  have h₃ : ω ^ 3 = 1 := by
    linear_combination (ω - 1) * hω
  have hsq₃ : (ω * ω) ^ 3 = 1 := by
    simp only [mul_pow, h₃, mul_one]
  have hdiag (x : K) (hx : x ^ 3 = 1) : edgeInd x x = 1 := by
    dsimp only [edgeInd]
    linear_combination (x ^ 3 + 1) * hx + x ^ 6 * h₂
  have hsym (x y : K) : edgeInd x y = edgeInd y x := by
    dsimp only [edgeInd]
    ring
  have h01 : edgeInd 1 ω = 0 := by
    dsimp only [edgeInd]
    linear_combination ω ^ 2 * hω
  have h02 : edgeInd 1 (ω * ω) = 0 := by
    dsimp only [edgeInd]
    linear_combination ω ^ 4 * hω + ω ^ 5 * h₃
  have h12 : edgeInd ω (ω * ω) = 0 := by
    dsimp only [edgeInd]
    linear_combination ω ^ 6 * hω + ω ^ 6 * (1 + ω) * h₃
  fin_cases a <;> fin_cases b <;> simp +decide only [chi, ite_true, ite_false]
  all_goals
    first
    | exact hdiag 1 (by simp only [one_pow])
    | exact hdiag ω h₃
    | exact hdiag (ω * ω) hsq₃
    | exact h01
    | exact h02
    | exact h12
    | exact (hsym _ _).trans h01
    | exact (hsym _ _).trans h02
    | exact (hsym _ _).trans h12

theorem delta_eq_kernel {K : Type} [Field K] (h₂ : (2 : K) = 0) (a b : Fin 3) :
    (if a = b then (1 : K) else 0) = 1 + colorL a * colorR b + colorR a * colorL b := by
  have h11 : (1 : K) + 1 = 0 := by
    linear_combination h₂
  fin_cases a <;> fin_cases b <;> simp +decide [colorL, colorR, h11]

noncomputable def feature {K : Type} [Field K] (p : ℕ) :
    Matrix (Fin p → Fin 3) (Option (Fin p ⊕ Fin p)) K :=
  Matrix.of fun x i =>
    match i with
    | none => 1
    | some (Sum.inl u) => colorL (x u)
    | some (Sum.inr u) => colorR (x u)

private def featureTestRow {p : ℕ} : (Fin p ⊕ Fin p) → Fin p → Fin 3
  | Sum.inl u => fun v => if v = u then 1 else 2
  | Sum.inr u => fun v => if v = u then 0 else 2

private theorem feature_testRow_delta {K : Type} [Field K] {p : ℕ}
    (s : Fin p ⊕ Fin p) (i : Option (Fin p ⊕ Fin p)) :
    feature (K := K) p (featureTestRow s) i - feature p (fun _ => 2) i =
      if i = some s then -1 else 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases s with
  | inl u =>
    cases i with
    | none => simp [feature]
    | some i =>
      cases i with
      | inl v =>
        by_cases h : v = u <;> simp [feature, featureTestRow, colorL, h, h21]
      | inr v =>
        by_cases h : v = u <;> simp [feature, featureTestRow, colorR, h, h10, h20]
  | inr u =>
    cases i with
    | none => simp [feature]
    | some i =>
      cases i with
      | inl v =>
        by_cases h : v = u <;> simp [feature, featureTestRow, colorL, h, h01, h21]
      | inr v =>
        by_cases h : v = u <;> simp [feature, featureTestRow, colorR, h, h20]

theorem feature_injective {K : Type} [Field K] (p : ℕ) :
    Function.Injective (feature (K := K) p).mulVecLin := by
  have kernelZero (c : Option (Fin p ⊕ Fin p) → K)
      (hc : (feature (K := K) p).mulVecLin c = 0) : c = 0 := by
    have heval (x : Fin p → Fin 3) : (∑ i, feature p x i * c i) = 0 :=
      congrFun hc x
    have hsome (s : Fin p ⊕ Fin p) : c (some s) = 0 := by
      have hz : 0 = -c (some s) := calc
        0 = (∑ i, feature p (featureTestRow s) i * c i) -
            (∑ i, feature p (fun _ => (2 : Fin 3)) i * c i) := by
          simp only [heval, sub_zero]
        _ = ∑ i, (if i = some s then (-1 : K) else 0) * c i := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [← sub_mul, feature_testRow_delta]
        _ = -c (some s) := by
          rw [Finset.sum_eq_single (some s)]
          · simp
          · intro i _ hi
            simp [hi]
          · simp
      simpa using hz.symm
    have hnone : c none = 0 := calc
      c none = ∑ i, feature p (fun _ => (2 : Fin 3)) i * c i := by
        rw [Finset.sum_eq_single none]
        · simp [feature]
        · intro i _ hi
          cases i with
          | none => exact (hi rfl).elim
          | some s => simp [hsome s]
        · simp
      _ = 0 := heval _
    funext i
    cases i with
    | none => exact hnone
    | some s => exact hsome s
  intro v w hvw
  apply sub_eq_zero.mp
  apply kernelZero
  rw [map_sub, hvw, sub_self]

private theorem rank_mul_of_injective {K l m n : Type} [Field K] [Fintype m] [Fintype n]
    (U : Matrix l m K) (B : Matrix m n K) (h : Function.Injective U.mulVecLin) :
    (U * B).rank = B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective U.mulVecLin h _).finrank_eq.symm

private theorem rank_blocks {K m m' n n' : Type} [Field K] [Fintype n] [Fintype n']
    (A : Matrix m n K) (D : Matrix m' n' K) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let e₁ := LinearEquiv.sumArrowLequivProdArrow m m' K K
  let e₂ := LinearEquiv.sumArrowLequivProdArrow n n' K K
  have h : e₁.toLinearMap.comp (Matrix.fromBlocks A 0 0 D).mulVecLin =
      (A.mulVecLin.prodMap D.mulVecLin).comp e₂.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> funext i <;>
      simp [e₁, e₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  calc
    _ = Module.finrank K (LinearMap.range (e₁.toLinearMap.comp (Matrix.fromBlocks A 0 0 D).mulVecLin)) := by
      rw [Matrix.rank, LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective _ e₁.injective _).finrank_eq
    _ = _ := by
      rw [h, LinearMap.range_comp_of_range_eq_top _ e₂.range, LinearMap.range_prodMap]
      exact (Submodule.prodEquiv _ _).finrank_eq.trans Module.finrank_prod

private def coeff {K : Type} [Field K] {p q : ℕ} (S : K) (A : Matrix (Fin p) (Fin q) K) :
    Matrix (Option (Fin p ⊕ Fin p)) (Option (Fin q ⊕ Fin q)) K :=
  Matrix.of fun i j => match i, j with
    | none, none => S
    | some (.inl u), some (.inr v) => A u v
    | some (.inr u), some (.inl v) => A u v
    | _, _ => 0

private def coeffIndex (p : ℕ) : Unit ⊕ (Fin p ⊕ Fin p) ≃ Option (Fin p ⊕ Fin p) where
  toFun := fun x => match x with
    | .inl _ => none
    | .inr i => some i
  invFun := fun x => match x with
    | none => .inl ()
    | some i => .inr i
  left_inv := by rintro (⟨⟩ | i) <;> rfl
  right_inv := by rintro (_ | i) <;> rfl

private theorem coeff_rank {K : Type} [Field K] {p q : ℕ} (S : K)
    (A : Matrix (Fin p) (Fin q) K) :
    (coeff S A).rank = (S • (1 : Matrix Unit Unit K)).rank + (A.rank + A.rank) := by
  let e := ((Equiv.refl Unit).sumCongr (Equiv.sumComm (Fin q) (Fin q))).trans (coeffIndex q)
  have h : (coeff S A).submatrix (coeffIndex p) e =
      Matrix.fromBlocks (S • (1 : Matrix Unit Unit K)) 0 0 (Matrix.fromBlocks A 0 0 A) := by
    ext i j
    rcases i with ⟨⟩ | (i | i) <;> rcases j with ⟨⟩ | (j | j) <;>
      simp [coeff, coeffIndex, e]
  rw [← Matrix.rank_submatrix (coeff S A) (coeffIndex p) e, h, rank_blocks, rank_blocks]

private noncomputable def factored {K : Type} [Field K] {p q : ℕ} (S : K)
    (A : Matrix (Fin p) (Fin q) K) : Matrix (Fin p → Fin 3) (Fin q → Fin 3) K :=
  (feature p * coeff S A : Matrix (Fin p → Fin 3) (Option (Fin q ⊕ Fin q)) K) *
    (feature q).transpose

private theorem factored_eq {K : Type} [Field K] {p q : ℕ} (h₂ : (2 : K) = 0)
    (A : Matrix (Fin p) (Fin q) K) (x : Fin p → Fin 3) (y : Fin q → Fin 3) :
    let S := ∑ u, ∑ v, A u v
    (∑ u, ∑ v, A u v * (if x u = y v then 1 else 0)) =
      factored S A x y := by
  intro S
  let P : Matrix (Fin p → Fin 3) (Option (Fin q ⊕ Fin q)) K := feature p * coeff S A
  change _ = (P * (feature q).transpose : Matrix (Fin p → Fin 3) (Fin q → Fin 3) K) x y
  have h0 : P x none = S := by
    simp [P, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type, feature, coeff]
  have hL (v : Fin q) : P x (some (.inl v)) = ∑ u, colorR (x u) * A u v := by
    simp [P, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type, feature, coeff]
  have hR (v : Fin q) : P x (some (.inr v)) = ∑ u, colorL (x u) * A u v := by
    simp [P, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type, feature, coeff]
  have hterm (l : Fin p → K) (r : Fin q → K) :
      (∑ v, (∑ u, l u * A u v) * r v) = ∑ u, ∑ v, A u v * (l u * r v) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  simp_rw [delta_eq_kernel h₂, mul_add, mul_one, Finset.sum_add_distrib]
  simp only [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type, Matrix.transpose_apply,
    h0, hL, hR, feature, Matrix.of_apply, mul_one]
  rw [hterm (fun u => colorR (x u)) (fun v => colorL (y v)),
    hterm (fun u => colorL (x u)) (fun v => colorR (y v))]
  change S + _ + _ = S + (_ + _)
  ac_rfl

end PEqualNP.Outside.L_lib_7362_aux

open PEqualNP.Outside.L_lib_7362_aux in
theorem PEqualNP.Outside.L_lib_7362 :
  ∀ (K : Type) [Field K], (2 : K) = (0 : K) → ∀ (ω : K), ω * ω + ω + (1 : K) = (0 : K) →
    let chi (c : Fin 3) : K :=
      if c = (0 : Fin 3) then (1 : K) else if c = (1 : Fin 3) then ω else ω * ω
    let edgeInd (a b : K) : K :=
      a * a * b * b * (a * a + a * b + b * b)
    (∀ a b : Fin 3, edgeInd (chi a) (chi b) = if a = b then (1 : K) else (0 : K)) ∧
    (∀ (p q : ℕ) (A : Matrix (Fin p) (Fin q) K),
      let S : K :=
        (Finset.univ : Finset (Fin p)).sum (fun u : Fin p =>
          (Finset.univ : Finset (Fin q)).sum (fun v : Fin q => A u v))
      let M : Matrix (Fin p → Fin 3) (Fin q → Fin 3) K :=
        Matrix.of (fun (x : Fin p → Fin 3) (y : Fin q → Fin 3) =>
          (Finset.univ : Finset (Fin p)).sum (fun u : Fin p =>
            (Finset.univ : Finset (Fin q)).sum (fun v : Fin q =>
              A u v * edgeInd (chi (x u)) (chi (y v)))))
      (S = (0 : K) → Matrix.rank M = 2 * Matrix.rank A) ∧
      (S ≠ (0 : K) → Matrix.rank M = 2 * Matrix.rank A + 1) ∧
      (∀ (kL kR : ℕ) (sL : Fin kL → Fin p → Fin 3) (sR : Fin kR → Fin q → Fin 3),
        let Msub : Matrix (Fin kL) (Fin kR) K :=
          Matrix.of (fun (i : Fin kL) (j : Fin kR) => M (sL i) (sR j))
        (S = (0 : K) → Matrix.rank Msub ≤ 2 * Matrix.rank A) ∧
        (S ≠ (0 : K) → Matrix.rank Msub ≤ 2 * Matrix.rank A + 1))) := by
  classical
  intro K _ h₂ ω hω chi edgeInd
  have hedge (a b : Fin 3) : edgeInd (chi a) (chi b) = if a = b then 1 else 0 :=
    edge_eq_delta h₂ ω hω a b
  refine ⟨hedge, ?_⟩
  intro p q A S M
  have hM : M = factored S A := by
    ext x y
    change (∑ u, ∑ v, A u v * edgeInd (chi (x u)) (chi (y v))) = _
    simp_rw [hedge]
    exact factored_eq h₂ A x y
  have hr : M.rank = (coeff S A).rank := by
    rw [hM, factored, Matrix.mul_assoc, rank_mul_of_injective _ _ (feature_injective p)]
    rw [← Matrix.rank_transpose (coeff S A * (feature q).transpose), Matrix.transpose_mul,
      Matrix.transpose_transpose, rank_mul_of_injective _ _ (feature_injective q),
      Matrix.rank_transpose]
  rw [coeff_rank] at hr
  have hz (hS : S = 0) : M.rank = 2 * A.rank := by
    simpa only [hS, zero_smul, Matrix.rank_zero, zero_add, two_mul] using hr
  have hn (hS : S ≠ 0) : M.rank = 2 * A.rank + 1 := by
    have hs : (S • (1 : Matrix Unit Unit K)).rank = 1 := by
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hS),
        Matrix.rank_one]
      simp
    simpa only [hs, two_mul, Nat.add_comm 1] using hr
  refine ⟨hz, hn, ?_⟩
  intro kL kR sL sR Msub
  have hsub : Msub.rank ≤ M.rank := Matrix.rank_submatrix_le M sL sR
  exact ⟨fun hS => hsub.trans_eq (hz hS), fun hS => hsub.trans_eq (hn hS)⟩
