import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7504_aux

private def hadamard {K : Type} [Field K] {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => X i j * Y i j

private lemma rank_factor {K : Type} [Field K] {m n : ℕ} (X : Matrix (Fin m) (Fin n) K) :
    ∃ (U : Matrix (Fin m) (Fin X.rank) K) (V : Matrix (Fin X.rank) (Fin n) K), X = U * V := by
  let b := Module.finBasis K (LinearMap.range X.mulVecLin)
  let U : Matrix (Fin m) (Fin X.rank) K := Matrix.of fun i a => (b a : Fin m → K) i
  let V : Matrix (Fin X.rank) (Fin n) K := Matrix.of fun a j =>
    b.repr ⟨X.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ a
  refine ⟨U, V, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, U, V]
  have hcol : X.mulVec (Pi.single j 1) i = X i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsum := b.sum_repr ⟨X.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  have h1 := congrArg (fun v : LinearMap.range X.mulVecLin => (v : Fin m → K) i) hsum
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [← hcol, ← h1]
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma rank_mul_le_card {K : Type} [Field K] {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W1 : Matrix (Fin m) ι K) (W2 : Matrix ι (Fin n) K) :
    (W1 * W2).rank ≤ Fintype.card ι := by
  have hsub : LinearMap.range (W1 * W2).mulVecLin ≤ LinearMap.range W1.mulVecLin := by
    rintro v ⟨x, rfl⟩
    refine ⟨W2.mulVecLin x, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul]
  have h1 : Module.finrank K (LinearMap.range (W1 * W2).mulVecLin) ≤
      Module.finrank K (LinearMap.range W1.mulVecLin) :=
    Submodule.finrank_mono hsub
  have h2 : Module.finrank K (LinearMap.range W1.mulVecLin) ≤ Module.finrank K (ι → K) :=
    LinearMap.finrank_range_le W1.mulVecLin
  have h3 : Module.finrank K (ι → K) = Fintype.card ι := by
    rw [Module.finrank_pi]
  exact h1.trans (h2.trans h3.le)

private lemma rank_hadamard_le {K : Type} [Field K] {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) K) :
    (hadamard X Y).rank ≤ X.rank * Y.rank := by
  obtain ⟨U, V, hX⟩ := rank_factor X
  obtain ⟨P, Q, hY⟩ := rank_factor Y
  let W1 : Matrix (Fin m) (Fin X.rank × Fin Y.rank) K := Matrix.of fun i p => U i p.1 * P i p.2
  let W2 : Matrix (Fin X.rank × Fin Y.rank) (Fin n) K := Matrix.of fun p j => V p.1 j * Q p.2 j
  have hEq : hadamard X Y = W1 * W2 := by
    ext i j
    simp only [hadamard, Matrix.mul_apply, Matrix.of_apply, W1, W2]
    have hXij : X i j = (U * V) i j := congrFun (congrFun hX i) j
    have hYij : Y i j = (P * Q) i j := congrFun (congrFun hY i) j
    rw [hXij, hYij, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hEq]
  calc (W1 * W2).rank
    _ ≤ Fintype.card (Fin X.rank × Fin Y.rank) := rank_mul_le_card W1 W2
    _ = X.rank * Y.rank := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma rank_add_le_aux {K : Type} [Field K] {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) K) : (X + Y).rank ≤ X.rank + Y.rank := by
  have hsub : LinearMap.range (X + Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro v ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range X.mulVecLin) (LinearMap.range Y.mulVecLin)
  change Module.finrank K (LinearMap.range (X + Y).mulVecLin) ≤
    Module.finrank K (LinearMap.range X.mulVecLin) + Module.finrank K (LinearMap.range Y.mulVecLin)
  omega

private lemma rank_sum_le {K : Type} [Field K] {m n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → Matrix (Fin m) (Fin n) K) :
    (∑ t ∈ s, F t).rank ≤ ∑ t ∈ s, (F t).rank := by
  induction s using Finset.induction with
  | empty =>
    simp [Matrix.rank_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le_aux (F a) (∑ t ∈ s, F t)).trans (Nat.add_le_add_left ih _)

theorem solve : ∀ {K : Type} [Field K] (m n k : ℕ)
    (D : Matrix (Fin m) (Fin n) K)
    (M : Fin k → Matrix (Fin m) (Fin n) K)
    (A : Fin k → Fin m → Bool) (B : Fin k → Fin n → Bool),
    (∀ (i : Fin m) (j : Fin n),
      Finset.univ.sum (fun t : Fin k => if A t i = true ∧ B t j = true then M t i j else 0) = 1) →
    D.rank ≤ Finset.univ.sum (fun t : Fin k =>
      (M t).rank * (Matrix.of fun (i : Fin m) (j : Fin n) =>
        if A t i = true ∧ B t j = true then D i j else 0).rank) := by
  intro K _ m n k D M A B hsum
  let Dt : Fin k → Matrix (Fin m) (Fin n) K := fun t =>
    Matrix.of fun i j => if A t i = true ∧ B t j = true then D i j else 0
  have hD : D = ∑ t : Fin k, hadamard (M t) (Dt t) := by
    ext i j
    simp only [Matrix.sum_apply, hadamard, Matrix.of_apply, Dt]
    have hterm : ∀ t : Fin k,
        M t i j * (if A t i = true ∧ B t j = true then D i j else 0) =
          (if A t i = true ∧ B t j = true then M t i j else 0) * D i j := by
      intro t
      by_cases h : A t i = true ∧ B t j = true <;> simp [h]
    calc D i j = 1 * D i j := (one_mul _).symm
      _ = (Finset.univ.sum fun t : Fin k => if A t i = true ∧ B t j = true then M t i j else 0) * D i j := by
        rw [hsum i j]
      _ = Finset.univ.sum (fun t : Fin k => (if A t i = true ∧ B t j = true then M t i j else 0) * D i j) :=
        Finset.sum_mul _ _ _
      _ = Finset.univ.sum (fun t : Fin k => M t i j * (if A t i = true ∧ B t j = true then D i j else 0)) :=
        Finset.sum_congr rfl fun t _ => (hterm t).symm
  calc D.rank
    _ = (∑ t : Fin k, hadamard (M t) (Dt t)).rank := by rw [hD]
    _ ≤ ∑ t : Fin k, (hadamard (M t) (Dt t)).rank := rank_sum_le Finset.univ _
    _ ≤ ∑ t : Fin k, (M t).rank * (Dt t).rank :=
      Finset.sum_le_sum fun t _ => rank_hadamard_le (M t) (Dt t)

end PEqualNP.Outside.L_lib_7504_aux

theorem PEqualNP.Outside.L_lib_7504 : ∀ {K : Type} [Field K] (m n k : ℕ)
  (D : Matrix (Fin m) (Fin n) K)
  (M : Fin k → Matrix (Fin m) (Fin n) K)
  (A : Fin k → Fin m → Bool) (B : Fin k → Fin n → Bool),
  (∀ (i : Fin m) (j : Fin n),
    Finset.univ.sum (fun t : Fin k => if A t i = true ∧ B t j = true then M t i j else 0) = 1) →
  D.rank ≤ Finset.univ.sum (fun t : Fin k =>
    (M t).rank * (Matrix.of fun (i : Fin m) (j : Fin n) =>
      if A t i = true ∧ B t j = true then D i j else 0).rank) :=
  PEqualNP.Outside.L_lib_7504_aux.solve
