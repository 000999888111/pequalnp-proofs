import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3259

open Matrix

variable {n : ℕ}

noncomputable def fro (X : Matrix (Fin n) (Fin n) ℝ) : ℝ := (X.transpose * X).trace

lemma fro_eq (X : Matrix (Fin n) (Fin n) ℝ) : fro X = ∑ j, ∑ i, X i j ^ 2 := by
  simp only [fro, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

lemma fro_nonneg (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ fro X := by
  rw [fro_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma fro_zero (X : Matrix (Fin n) (Fin n) ℝ) (h : fro X = 0) : X = 0 := by
  rw [fro_eq] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 h j (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).1 h1 i (Finset.mem_univ _)
  simpa using h2

lemma exists_proj (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, E.transpose = E ∧ E * E = E ∧ E * A = A ∧
      E.trace = (A.rank : ℝ) := by
  set V := LinearMap.range (Matrix.toEuclideanLin A) with hV
  have hd : Module.finrank ℝ V = A.rank := by
    rw [hV]
    exact (Matrix.rank_eq_finrank_range_toLin A (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm ▸ by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  let b := stdOrthonormalBasis ℝ V
  let U : Matrix (Fin n) (Fin (Module.finrank ℝ V)) ℝ :=
    fun i k => (b k : EuclideanSpace ℝ (Fin n)) i
  have hU : U.transpose * U = 1 := by
    ext k l
    have h := orthonormal_iff_ite.1 b.orthonormal k l
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  refine ⟨U * U.transpose, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.transpose, hU, Matrix.one_mul]
  · ext i j
    have hmem : Matrix.toEuclideanLin A (EuclideanSpace.single j 1) ∈ V :=
      LinearMap.mem_range_self _ _
    have h := b.sum_repr' ⟨_, hmem⟩
    have h' := congrArg (fun v : V => (v : EuclideanSpace ℝ (Fin n)) i) h
    have hc : ∀ x, (Matrix.toEuclideanLin A (EuclideanSpace.single j 1)) x = A x j := by
      intro x
      simp [Matrix.toLpLin_apply, Matrix.mulVec_single]
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc] at h'
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← h']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    congr 1
    rw [Submodule.coe_inner, PiLp.inner_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hc]
    simp only [U, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  · rw [Matrix.trace_mul_comm, hU, Matrix.trace_one, Fintype.card_fin, hd]

lemma rank_add_le' (A B : Matrix (Fin n) (Fin n) ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans (Submodule.finrank_mono (t := LinearMap.range A.mulVecLin ⊔
    LinearMap.range B.mulVecLin) ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro x ⟨y, rfl⟩
  rw [Matrix.mulVecLin_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

lemma rank_sum_le' {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin n) (Fin n) ℝ) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

lemma fro_split (X Z : Matrix (Fin n) (Fin n) ℝ) (hZs : Z.transpose = Z) (hZ : Z * Z = Z) :
    fro (X * Z) ≤ fro X := by
  have key : ∀ W : Matrix (Fin n) (Fin n) ℝ, W.transpose = W → W * W = W →
      fro (X * W) = (X.transpose * X * W).trace := by
    intro W hs hi
    unfold fro
    rw [Matrix.transpose_mul, hs, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc, hi, Matrix.mul_assoc]
  have h1 := key Z hZs hZ
  have h2 := key (1 - Z) (by rw [Matrix.transpose_sub, Matrix.transpose_one, hZs])
    (by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hZ, sub_self, sub_zero])
  have h3 : fro (X * Z) + fro (X * (1 - Z)) = fro X := by
    rw [h1, h2, ← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    rfl
  have h4 := fro_nonneg (X * (1 - Z))
  linarith

end PEqualNP.Outside.L_lib_3259

open PEqualNP.Outside.L_lib_3259 in
theorem PEqualNP.Outside.L_lib_3259 : (∀ N r K : ℕ, 0 < r → r ≤ N →
  let I := Fin N
  let S := Fin K
  let Mat := Matrix I I ℝ
  let signs := fun (F : Mat) => ∀ i j, F i j = 1 ∨ F i j = -1
  ∀ (H : Mat) (F : S → Mat) (p : S → ℝ),
    signs H → H * H.transpose = (N : ℝ) • (1 : Mat) →
    (∀ s, signs (F s) ∧ (F s).rank ≤ r ∧ 0 < p s) → (∑ s, p s) = 1 →
    let M := ∑ s, p s • F s
    let τ := Real.sqrt ((r : ℝ) / N)
    let P := fun s => (τ / (N : ℝ)) • (F s * H.transpose)
    ∀ b : ℝ, 0 ≤ b → (∀ i j, b ≤ H i j * M i j) →
      b ≤ τ ∧ b^2 * ((N : ℝ) - (K : ℝ)*r) ≤ (N : ℝ)*(1-b)*(τ-b) ∧
      (b = τ →
        M = τ • H ∧ (∑ s, p s • P s) = ((r : ℝ) / N) • (1 : Mat) ∧
        (∀ s, (P s).transpose = P s ∧ P s * P s = P s ∧ (P s).rank = r ∧
          p s ≤ (r : ℝ) / N) ∧ N ≤ K*r ∧
        (K*r = N → (∀ s, p s = 1/(K : ℝ)) ∧
          ∀ s t, s ≠ t → P s * P t = 0))) := by
  intro N r K hr hrN I S Mat signs H F p hH hHH hF hp M τ P b hb0 hb
  have hN : 0 < N := lt_of_lt_of_le hr hrN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hτ : 0 < τ := Real.sqrt_pos.2 (div_pos hrR hNR)
  have hτ2 : τ ^ 2 = (r : ℝ) / N := Real.sq_sqrt (div_pos hrR hNR).le
  have hr' : (r : ℝ) = τ ^ 2 * N := by rw [hτ2]; field_simp
  have hPdef : ∀ s, P s = (τ / (N:ℝ)) • (F s * H.transpose) := fun _ => rfl
  have hMdef : M = ∑ s, p s • F s := rfl
  clear_value P M τ
  have hsq : ∀ (G : Matrix (Fin N) (Fin N) ℝ), (∀ i j, G i j = 1 ∨ G i j = -1) →
      ∀ i j, G i j ^ 2 = 1 := by
    intro G hG i j
    rcases hG i j with h | h <;> rw [h] <;> norm_num
  have hHH' : H.transpose * H = (N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    have h1 : H * ((N : ℝ)⁻¹ • H.transpose) = 1 := by
      rw [Matrix.mul_smul, hHH, smul_smul, inv_mul_cancel₀ hNR.ne', one_smul]
    have h2 := mul_eq_one_comm.1 h1
    rw [Matrix.smul_mul] at h2
    calc H.transpose * H = (N : ℝ) • ((N : ℝ)⁻¹ • (H.transpose * H)) := by
          rw [smul_smul, mul_inv_cancel₀ hNR.ne', one_smul]
      _ = (N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by rw [h2]
  have hfroF : ∀ s, fro (F s) = (N : ℝ) ^ 2 := by
    intro s
    rw [fro_eq]
    simp only [hsq (F s) (hF s).1]
    simp [I, sq]
  have hfroP : ∀ s, fro (P s) = r := by
    intro s
    have h1 : (F s * H.transpose).transpose * (F s * H.transpose)
        = H * ((F s).transpose * F s * H.transpose) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        Matrix.mul_assoc (F s).transpose]
    have h2 : ((F s * H.transpose).transpose * (F s * H.transpose)).trace
        = (N : ℝ) * (N : ℝ) ^ 2 := by
      rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, hHH', Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul]
      rw [show ((F s).transpose * F s).trace = fro (F s) from rfl, hfroF]
    rw [fro, hPdef, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      h2, smul_eq_mul, hr']
    field_simp
  have hrankP : ∀ s, (P s).rank ≤ r := by
    intro s
    have h : P s = F s * ((τ / (N:ℝ)) • H.transpose) := by rw [hPdef, Matrix.mul_smul]
    rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (hF s).2.1
  have hE : ∀ s, ∃ E : Matrix (Fin N) (Fin N) ℝ, E.transpose = E ∧ E * E = E ∧
      E * P s = P s ∧ E.trace = ((P s).rank : ℝ) ∧
      fro (P s - E) = (r : ℝ) - 2 * (P s).trace + ((P s).rank : ℝ) := by
    intro s
    obtain ⟨E, h1, h2, h3, h4⟩ := exists_proj (P s)
    refine ⟨E, h1, h2, h3, h4, ?_⟩
    have a1 : ((P s).transpose * E).trace = (P s).trace := by
      have : (P s).transpose * E = (P s).transpose := by
        have h := congrArg Matrix.transpose h3
        rwa [Matrix.transpose_mul, h1] at h
      rw [this, Matrix.trace_transpose]
    unfold fro
    rw [Matrix.transpose_sub, h1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, a1, h3, h2, h4,
      show ((P s).transpose * P s).trace = fro (P s) from rfl, hfroP]
    ring
  have htr : ∀ s, (P s).trace ≤ r := by
    intro s
    obtain ⟨E, _, _, _, _, h5⟩ := hE s
    have h6 := fro_nonneg (P s - E)
    have h7 : ((P s).rank : ℝ) ≤ r := by exact_mod_cast hrankP s
    linarith
  have htrF : ∀ s, (F s * H.transpose).trace = (N : ℝ) / τ * (P s).trace := by
    intro s
    rw [hPdef, Matrix.trace_smul, smul_eq_mul]
    field_simp
  have hconst : (N : ℝ) / τ * r = (N:ℝ)^2 * τ := by
    rw [hr']
    field_simp
  have htrFle : ∀ s, (F s * H.transpose).trace ≤ (N:ℝ)^2 * τ := by
    intro s
    rw [htrF, ← hconst]
    exact mul_le_mul_of_nonneg_left (htr s) (div_pos hNR hτ).le
  have htrM : (M * H.transpose).trace = ∑ s, p s * (F s * H.transpose).trace := by
    rw [hMdef, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have htrMle : (M * H.transpose).trace ≤ (N:ℝ)^2 * τ := by
    rw [htrM]
    calc ∑ s, p s * (F s * H.transpose).trace ≤ ∑ s, p s * ((N:ℝ)^2 * τ) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (htrFle s) (hF s).2.2.le
      _ = (N:ℝ)^2 * τ := by rw [← Finset.sum_mul, hp, one_mul]
  have hsum : (∑ i, ∑ j, H i j * M i j) = (M * H.transpose).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hcard : ∀ c : ℝ, (∑ _i : Fin N, ∑ _j : Fin N, c) = (N:ℝ)^2 * c := by
    intro c
    simp [sq, mul_assoc]
  have hlow : (N:ℝ)^2 * b ≤ (M * H.transpose).trace := by
    rw [← hsum, ← hcard]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
  have hbτ : b ≤ τ :=
    le_of_mul_le_mul_left (hlow.trans htrMle) (pow_pos hNR 2)
  have hMabs : ∀ i j, H i j * M i j ≤ 1 := by
    intro i j
    have hM : M i j = ∑ s, p s * F s i j := by
      rw [hMdef, Matrix.sum_apply]
      rfl
    rw [hM, Finset.mul_sum, ← hp]
    refine Finset.sum_le_sum fun s _ => ?_
    have hps := (hF s).2.2.le
    rcases hH i j with h | h <;> rcases (hF s).1 i j with h' | h' <;> rw [h, h'] <;> linarith
  have hfroD : fro (M - b • H) = ∑ i, ∑ j, (H i j * M i j - b)^2 := by
    rw [fro_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h := hsq H hH i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (b^2 - (M i j)^2) * h
  have hup : fro (M - b • H) ≤ (1 - b) * ((M * H.transpose).trace - (N:ℝ)^2 * b) := by
    rw [hfroD, ← hsum, ← hcard b, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith [hMabs i j]) (by linarith [hb i j])
  have hb1 : b ≤ 1 := by
    have i0 : Fin N := ⟨0, hN⟩
    exact (hb i0 i0).trans (hMabs i0 i0)
  have hrankM : M.rank ≤ K * r := by
    rw [hMdef]
    refine (rank_sum_le' Finset.univ (fun s => p s • F s)).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => r) fun s _ => ?_).trans (by simp [S])
    have h : p s • F s = F s * (p s • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (hF s).2.1
  have hker : b^2 * (N:ℝ) * ((N:ℝ) - (K:ℝ)*r) ≤ fro (M - b • H) := by
    obtain ⟨E, h1, h2, h3, h4⟩ := exists_proj M.transpose
    set Z : Matrix (Fin N) (Fin N) ℝ := 1 - E with hZ
    have hZs : Z.transpose = Z := by rw [hZ, Matrix.transpose_sub, Matrix.transpose_one, h1]
    have hZZ : Z * Z = Z := by
      rw [hZ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h2, sub_self, sub_zero]
    have hMZ : M * Z = 0 := by
      have h := congrArg Matrix.transpose h3
      rw [Matrix.transpose_mul, h1, Matrix.transpose_transpose] at h
      rw [hZ, Matrix.mul_sub, Matrix.mul_one, h, sub_self]
    have hle := fro_split (M - b • H) Z hZs hZZ
    have heq : fro ((M - b • H) * Z) = b^2 * (N:ℝ) * Z.trace := by
      have h5 : (M - b • H) * Z = -(b • (H * Z)) := by
        rw [Matrix.sub_mul, hMZ, zero_sub, Matrix.smul_mul]
      have h6 : (H * Z).transpose * (H * Z) = (N:ℝ) • Z := by
        rw [Matrix.transpose_mul, hZs, Matrix.mul_assoc, ← Matrix.mul_assoc H.transpose, hHH',
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hZZ]
      unfold fro
      rw [h5, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h6, smul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul]
      ring
    have htrZ : (N:ℝ) - (K:ℝ)*r ≤ Z.trace := by
      rw [hZ, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, h4, Matrix.rank_transpose]
      have : (M.rank : ℝ) ≤ (K:ℝ)*r := by exact_mod_cast hrankM
      linarith
    rw [heq] at hle
    exact (mul_le_mul_of_nonneg_left htrZ (mul_nonneg (sq_nonneg b) hNR.le)).trans hle
  refine ⟨hbτ, ?_, ?_⟩
  · have h1 : (1 - b) * ((M * H.transpose).trace - (N:ℝ)^2 * b)
        ≤ (1 - b) * ((N:ℝ)^2 * τ - (N:ℝ)^2 * b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 := hker.trans (hup.trans h1)
    refine le_of_mul_le_mul_left ?_ hNR
    calc (N:ℝ) * (b^2 * ((N:ℝ) - (K:ℝ)*r)) = b^2 * (N:ℝ) * ((N:ℝ) - (K:ℝ)*r) := by ring
      _ ≤ (1 - b) * ((N:ℝ)^2 * τ - (N:ℝ)^2 * b) := h2
      _ = (N:ℝ) * ((N:ℝ)*(1-b)*(τ-b)) := by ring
  · intro hbeq
    have htrMeq : (M * H.transpose).trace = (N:ℝ)^2 * τ :=
      le_antisymm htrMle (hbeq ▸ hlow)
    have hD : M - b • H = 0 := by
      apply fro_zero
      refine le_antisymm ?_ (fro_nonneg _)
      refine hup.trans (le_of_eq ?_)
      rw [htrMeq, hbeq, sub_self, mul_zero]
    have hMH : M = τ • H := by
      rw [← hbeq]
      exact sub_eq_zero.1 hD
    have htrP : ∀ s, (P s).trace = r := by
      have h0 : (∑ s, p s * ((N:ℝ)^2 * τ - (F s * H.transpose).trace)) = 0 := by
        simp only [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, ← htrM, htrMeq, sub_self]
      intro s
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
        mul_nonneg (hF t).2.2.le (sub_nonneg.2 (htrFle t)))).1 h0 s (Finset.mem_univ _)
      have h2 : (N:ℝ)^2 * τ - (F s * H.transpose).trace = 0 :=
        (mul_eq_zero.1 h1).resolve_left (hF s).2.2.ne'
      have h3 : (N : ℝ) / τ * (P s).trace = (N : ℝ) / τ * r := by
        rw [hconst, ← htrF]
        linarith
      exact mul_left_cancel₀ (div_pos hNR hτ).ne' h3
    have hproj : ∀ s, (P s).transpose = P s ∧ P s * P s = P s ∧ (P s).rank = r := by
      intro s
      obtain ⟨E, h1, h2, _, _, h5⟩ := hE s
      have h6 := fro_nonneg (P s - E)
      have h7 : ((P s).rank : ℝ) ≤ r := by exact_mod_cast hrankP s
      rw [htrP] at h5
      have h8 : ((P s).rank : ℝ) = r := by linarith
      have h9 : P s = E := by
        refine sub_eq_zero.1 (fro_zero _ ?_)
        rw [h5, h8]
        ring
      refine ⟨?_, ?_, by exact_mod_cast h8⟩
      · rw [h9]; exact h1
      · rw [h9]; exact h2
    have hmean : (∑ s, p s • P s) = ((r : ℝ) / N) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      have h1 : (∑ s, p s • P s) = (τ / (N:ℝ)) • (M * H.transpose) := by
        rw [hMdef, Matrix.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hPdef, Matrix.smul_mul, smul_comm]
      rw [h1, hMH, Matrix.smul_mul, hHH, smul_smul, smul_smul, ← hτ2]
      congr 1
      field_simp
    have hkey : ∀ s, (∑ t, p t * fro (P t * P s)) = (r:ℝ) / N * r := by
      intro s
      have h1 : ∀ t, fro (P t * P s) = (P s * P t * P s).trace := by
        intro t
        unfold fro
        rw [Matrix.transpose_mul, (hproj s).1, (hproj t).1, Matrix.mul_assoc,
          ← Matrix.mul_assoc (P t), (hproj t).2.1, ← Matrix.mul_assoc]
      have h2 : P s * (∑ t, p t • P t) * P s = ((r : ℝ) / N) • P s := by
        rw [hmean, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, (hproj s).2.1]
      have h3 := congrArg Matrix.trace h2
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul, htrP,
        smul_eq_mul] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hself : ∀ s, fro (P s * P s) = r := by
      intro s
      rw [(hproj s).2.1, hfroP]
    have hnn : ∀ s t, 0 ≤ p t * fro (P t * P s) := fun s t =>
      mul_nonneg (hF t).2.2.le (fro_nonneg _)
    have hple : ∀ s, p s ≤ (r:ℝ) / N := by
      intro s
      have h1 := Finset.single_le_sum (fun t _ => hnn s t) (Finset.mem_univ s)
      rw [hkey, hself] at h1
      exact le_of_mul_le_mul_right h1 hrR
    have hKr : N ≤ K * r := by
      have h1 : (1:ℝ) ≤ (K:ℝ) * ((r:ℝ)/N) := by
        rw [← hp]
        refine (Finset.sum_le_sum (g := fun _ => (r:ℝ)/N) fun s _ => hple s).trans (le_of_eq ?_)
        simp [S]
      rw [← mul_div_assoc, le_div_iff₀ hNR, one_mul] at h1
      exact_mod_cast h1
    refine ⟨hMH, hmean, fun s => ⟨(hproj s).1, (hproj s).2.1, (hproj s).2.2, hple s⟩, hKr, ?_⟩
    intro hKrN
    have hKpos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h, zero_mul] at hKrN
        omega
      · exact h
    have hKR : (0:ℝ) < K := by exact_mod_cast hKpos
    have hrN' : (r:ℝ) / N = 1 / (K:ℝ) := by
      have h : (K:ℝ) * r = N := by exact_mod_cast hKrN
      rw [div_eq_div_iff hNR.ne' hKR.ne']
      linear_combination h
    have hpeq : ∀ s, p s = 1/(K:ℝ) := by
      have h0 : (∑ s, (1/(K:ℝ) - p s)) = 0 := by
        rw [Finset.sum_sub_distrib, hp]
        simp [S, hKR.ne']
      intro s
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
        sub_nonneg.2 (hrN' ▸ hple t))).1 h0 s (Finset.mem_univ _)
      linarith
    refine ⟨hpeq, fun s t hst => ?_⟩
    have h1 := hkey t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), hself, hpeq t, hrN'] at h1
    have h2 : (∑ u ∈ Finset.univ.erase t, p u * fro (P u * P t)) = 0 := by linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hnn t u)).1 h2 s
      (Finset.mem_erase.2 ⟨hst, Finset.mem_univ _⟩)
    exact fro_zero _ ((mul_eq_zero.1 h3).resolve_left (hF s).2.2.ne')
