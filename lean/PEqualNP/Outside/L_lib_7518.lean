import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7518

open scoped Kronecker

def sg : Matrix (ZMod 3) (ZMod 3) (ZMod 3) := Matrix.of fun r c => if c = r + 1 then 1 else 0
def sg2 : Matrix (ZMod 3) (ZMod 3) (ZMod 3) := Matrix.of fun r c => if c = r + 2 then 1 else 0
def P0 : Matrix (ZMod 3) (ZMod 3) (ZMod 3) := Matrix.of fun r c => if c = 0 then 1 else if c = 1 then r else if r = 2 then 1 else 0
def Pi0 : Matrix (ZMod 3) (ZMod 3) (ZMod 3) := Matrix.of fun r c => if c = r then 1 else if r = 0 then 0 else if c = 0 then (if r = 1 then 2 else 1) else if r = 2 ∧ c = 1 then 1 else 0

theorem inv0 : Pi0 * P0 = 1 := by decide +kernel
theorem tri1 : ∀ r c : Fin 3, c < r → (Pi0 * sg * P0) r c = 0 := by decide +kernel
theorem tri2 : ∀ r c : Fin 3, c < r → (Pi0 * sg2 * P0) r c = 0 := by decide +kernel
theorem dia1 : ∀ r : Fin 3, (Pi0 * sg * P0) r r = 1 := by decide +kernel
theorem dia2 : ∀ r : Fin 3, (Pi0 * sg2 * P0) r r = 1 := by decide +kernel

theorem tri0 : ∀ r c : Fin 3, c < r → (Pi0 * P0) r c = 0 := by decide +kernel
theorem dia0 : ∀ r : Fin 3, (Pi0 * P0) r r = 1 := by decide +kernel
theorem three : ∀ a b : ZMod 3, (b = a ∧ b ≠ a + 1 ∧ b ≠ a + 2) ∨ (b ≠ a ∧ b = a + 1 ∧ b ≠ a + 2) ∨
    (b ≠ a ∧ b ≠ a + 1 ∧ b = a + 2) := by decide +kernel

theorem entry {R : Type} [CommRing R] (φ : ZMod 3 →+* R) (a b : ZMod 3) (p q r : R) :
    (if b = a then p else if b = a + 1 then q else r) =
      (if a = b then 1 else 0) * p + φ (if b = a + 1 then 1 else 0) * q + φ (if b = a + 2 then 1 else 0) * r := by
  rcases three a b with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [if_pos h1, if_pos h1.symm, if_neg h2, if_neg h3]; simp
  · rw [if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_pos h2, if_neg h3]; simp
  · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg h2, if_pos h3]; simp

theorem conj {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Pi X P : Matrix (ZMod 3) (ZMod 3) R) (A : Matrix ι ι R) :
    (Pi ⊗ₖ (1 : Matrix ι ι R)) * (X ⊗ₖ A) * (P ⊗ₖ (1 : Matrix ι ι R)) = (Pi * X * P) ⊗ₖ A := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

def Tm {R : Type} [CommRing R] {ι : Type} (φ : ZMod 3 →+* R) (A B C : Matrix ι ι R) :
    Matrix (ZMod 3 × ι) (ZMod 3 × ι) R :=
  ((Pi0 * P0).map φ) ⊗ₖ A + ((Pi0 * sg * P0).map φ) ⊗ₖ B + ((Pi0 * sg2 * P0).map φ) ⊗ₖ C

theorem Tm_apply {R : Type} [CommRing R] {ι : Type} (φ : ZMod 3 →+* R) (A B C : Matrix ι ι R)
    (r c : ZMod 3) (i j : ι) :
    Tm φ A B C (r, i) (c, j) = φ ((Pi0 * P0) r c) * A i j + φ ((Pi0 * sg * P0) r c) * B i j
      + φ ((Pi0 * sg2 * P0) r c) * C i j := rfl

theorem Tm_det {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ZMod 3 →+* R)
    (A B C : Matrix ι ι R) : (Tm φ A B C).det = (A + B + C).det ^ 3 := by
  let b : ZMod 3 × ι → Fin 3 := fun x => x.1
  have hbt : (Tm φ A B C).BlockTriangular b := by
    rintro ⟨r, i⟩ ⟨c, j⟩ h
    have h' : @LT.lt (Fin 3) _ c r := h
    rw [Tm_apply, tri0 r c h', tri1 r c h', tri2 r c h']
    simp
  rw [hbt.det_fintype]
  have hk : ∀ k : Fin 3, ((Tm φ A B C).toSquareBlock b k).det = (A + B + C).det := by
    intro k
    let e : ι ≃ {x : ZMod 3 × ι // b x = k} :=
      ⟨fun i => ⟨(k, i), rfl⟩, fun x => x.1.2, fun i => rfl, by rintro ⟨⟨a, i⟩, h⟩; cases h; rfl⟩
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    show φ ((Pi0 * P0) k k) * A i j + φ ((Pi0 * sg * P0) k k) * B i j + φ ((Pi0 * sg2 * P0) k k) * C i j = (A + B + C) i j
    rw [dia0 k, dia1 k, dia2 k]
    simp
  simp [hk]

theorem circ_det (R : Type) [CommRing R] [CharP R 3] (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι R) (M : Matrix (ZMod 3 × ι) (ZMod 3 × ι) R)
    (hM : ∀ x y, M x y = if y.1 = x.1 then A x.2 y.2 else if y.1 = x.1 + 1 then B x.2 y.2 else C x.2 y.2) :
    M.det = (A + B + C).det ^ 3 := by
  let φ : ZMod 3 →+* R := ZMod.castHom (dvd_refl 3) R
  have hMk : M = (1 : Matrix (ZMod 3) (ZMod 3) R) ⊗ₖ A + (sg.map φ) ⊗ₖ B + (sg2.map φ) ⊗ₖ C := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [hM]
    exact entry φ a b (A i j) (B i j) (C i j)
  have hφ1 : (1 : Matrix (ZMod 3) (ZMod 3) (ZMod 3)).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
  have hT : ((Pi0.map φ) ⊗ₖ (1 : Matrix ι ι R)) * M * ((P0.map φ) ⊗ₖ (1 : Matrix ι ι R)) = Tm φ A B C := by
    rw [hMk, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, conj, conj, conj, Matrix.mul_one]
    unfold Tm
    simp only [Matrix.map_mul]
  have hQ : ((Pi0.map φ) ⊗ₖ (1 : Matrix ι ι R)).det * ((P0.map φ) ⊗ₖ (1 : Matrix ι ι R)).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.map_mul, inv0, hφ1,
      Matrix.one_kronecker_one, Matrix.det_one]
  have hd := congrArg Matrix.det hT
  rw [Matrix.det_mul, Matrix.det_mul, Tm_det] at hd
  linear_combination hd + (-(M.det)) * hQ

end PEqualNP.Outside.L_lib_7518

theorem PEqualNP.Outside.L_lib_7518 : (∀ (K : Type) [Field K] [CharP K 3] (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι K),
  let M : Matrix (ZMod 3 × ι) (ZMod 3 × ι) K := fun x y =>
    if y.1 = x.1 then A x.2 y.2
    else if y.1 = x.1 + 1 then B x.2 y.2
    else C x.2 y.2
  M.charpoly = (A + B + C).charpoly ^ 3) := by
  intro K _ _ ι _ _ A B C M
  show (Matrix.charmatrix M).det = (Matrix.charmatrix (A + B + C)).det ^ 3
  have hs : Matrix.charmatrix (A + B + C) = Matrix.charmatrix A + -(B.map Polynomial.C) + -(C.map Polynomial.C) := by
    ext i j
    simp [Matrix.charmatrix_apply]
    ring
  rw [hs]
  apply PEqualNP.Outside.L_lib_7518.circ_det
  rintro ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.charmatrix_apply]
  show (Matrix.diagonal fun _ => Polynomial.X) (a, i) (b, j) - Polynomial.C (if b = a then A i j else if b = a + 1 then B i j else C i j) = _
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Prod.mk.injEq, Matrix.neg_apply, Matrix.map_apply]
  by_cases h1 : b = a
  · subst h1
    simp
  · by_cases h2 : b = a + 1
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]
