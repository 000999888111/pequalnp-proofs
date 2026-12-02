import Mathlib.Data.Matrix.Mul

namespace PEqualNP.Outside.L_lib_7333

private lemma square_one_add {S : Type*} [Ring S] (z : S) (hz : z + z = 0) :
    (1 + z) * (1 + z) = 1 + z * z := by
  calc
    (1 + z) * (1 + z) = 1 + (z + z) + z * z := by
      simp only [add_mul, mul_add, one_mul, mul_one]
      ac_rfl
    _ = 1 + z * z := by rw [hz, add_zero]

private lemma square_expansion {S : Type*} [Ring S] (a b : S)
    (ha : a * a = 0) (hb : b * b = 0) :
    (a + b + a * b) * (a + b + a * b) =
      a * b + b * a + a * b * a + b * a * b + a * b * a * b := by
  have hab : a * (a * b) = 0 := by rw [← mul_assoc, ha, zero_mul]
  simp only [add_mul, mul_add, mul_assoc, ha, hb, hab, zero_mul, mul_zero,
    zero_add, add_zero, add_assoc]
  rw [add_left_comm (a * (b * a)) (a * b), add_left_comm (b * a) (a * b)]

private lemma product_square {S : Type*} [Ring S] (a b : S)
    (ha : a * a = 0) (hb : b * b = 0) (hdouble : ∀ z : S, z + z = 0) :
    (1 + a) * (1 + b) * (1 + a) * (1 + b) =
      1 + (a * b + b * a) + a * b * a + b * a * b + a * b * a * b := by
  have hprod : (1 + a) * (1 + b) = 1 + (a + b + a * b) := by
    simp only [add_mul, mul_add, one_mul, mul_one]
    ac_rfl
  rw [mul_assoc ((1 + a) * (1 + b)) (1 + a) (1 + b), hprod,
    square_one_add _ (hdouble _), square_expansion a b ha hb]
  ac_rfl

end PEqualNP.Outside.L_lib_7333

theorem PEqualNP.Outside.L_lib_7333 : ∀ {R : Type} [CommRing R], (2 : R) = 0 → ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin k) R), A * A = 0 → B * B = 0 → (∀ x y : R, let MA : Matrix (Fin k) (Fin k) R := 1 + x • A; let MB : Matrix (Fin k) (Fin k) R := 1 + y • B; MA * MA = 1 ∧ MB * MB = 1 ∧ MA * MB * MA * MB = 1 + (x * y) • (A * B + B * A) + (x * x * y) • (A * B * A) + (x * y * y) • (B * A * B) + (x * x * y * y) • (A * B * A * B)) ∧ (A * B * A = 0 → B * A * B = 0 → let C : Matrix (Fin k) (Fin k) R := A * B + B * A; A * C = 0 ∧ C * A = 0 ∧ B * C = 0 ∧ C * B = 0 ∧ C * C = 0) := by
  intro R _ htwo k A B hAA hBB
  constructor
  · intro x y
    change (1 + x • A) * (1 + x • A) = 1 ∧ (1 + y • B) * (1 + y • B) = 1 ∧ _
    have hdouble (Z : Matrix (Fin k) (Fin k) R) : Z + Z = 0 := by
      calc
        Z + Z = ((1 : R) + 1) • Z := by rw [add_smul, one_smul]
        _ = 0 := by rw [one_add_one_eq_two, htwo, zero_smul]
    have hx : (x • A) * (x • A) = 0 := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, hAA, smul_zero]
    have hy : (y • B) * (y • B) = 0 := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, hBB, smul_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [PEqualNP.Outside.L_lib_7333.square_one_add _ (hdouble _), hx, add_zero]
    · rw [PEqualNP.Outside.L_lib_7333.square_one_add _ (hdouble _), hy, add_zero]
    · change (1 + x • A) * (1 + y • B) * (1 + x • A) * (1 + y • B) = _
      rw [PEqualNP.Outside.L_lib_7333.product_square _ _ hx hy hdouble]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add,
        mul_comm y x, mul_left_comm y x, mul_assoc]
  · intro hABA hBAB
    let C := A * B + B * A
    change A * C = 0 ∧ C * A = 0 ∧ B * C = 0 ∧ C * B = 0 ∧ C * C = 0
    have hAC : A * C = 0 := by
      simp only [C, mul_add, ← mul_assoc, hAA, hABA, zero_mul, add_zero]
    have hCA : C * A = 0 := by
      dsimp only [C]
      rw [add_mul, hABA, mul_assoc B A A, hAA, mul_zero, add_zero]
    have hBC : B * C = 0 := by
      simp only [C, mul_add, ← mul_assoc, hBB, hBAB, zero_mul, add_zero]
    have hCB : C * B = 0 := by
      dsimp only [C]
      rw [add_mul, hBAB, mul_assoc A B B, hBB, mul_zero, add_zero]
    refine ⟨hAC, hCA, hBC, hCB, ?_⟩
    change C * (A * B + B * A) = 0
    simp only [mul_add, ← mul_assoc, hCA, hCB, zero_mul, add_zero]
