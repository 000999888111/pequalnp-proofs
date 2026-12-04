import Mathlib

theorem PEqualNP.Outside.L_lib_14289 :
    (let qZ : ℤ → ℤ → ℤ := fun x y => x * x + x * y + y * y - 1;
     ∀ a b c : ℤ,
      (c - a) * qZ a b + (a - b) * qZ b c + (b - c) * qZ c a +
        (a ^ 3 - a) + (b ^ 3 - b) + (c ^ 3 - c) + (a + b + c) = 3 * a * b * c) ∧
    (let q3 : ZMod 3 → ZMod 3 → ZMod 3 := fun x y => x * x + x * y + y * y - 1;
     let T3 : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 := fun a b c =>
      (c - a) * q3 a b + (a - b) * q3 b c + (b - c) * q3 c a;
     ∀ a b c d : ZMod 3,
      T3 a b c = -(a + b + c) ∧
      T3 a b c - T3 a b d = d - c ∧
      (T3 a b c - T3 a b d) * (T3 a b c - T3 a b d) - q3 c d = 1) := by
  constructor
  · intro qZ a b c
    dsimp only [qZ]
    ring
  · intro q3 T3 a b c d
    have hthree : (3 : ZMod 3) = 0 := by decide
    have hcube (x : ZMod 3) : x ^ 3 = x := by
      revert x
      decide
    have hT (x : ZMod 3) : T3 a b x = -(a + b + x) := by
      calc
        T3 a b x = (3 : ZMod 3) * a * b * x - a ^ 3 - b ^ 3 - x ^ 3 := by
          dsimp only [T3, q3]
          ring
        _ = -(a + b + x) := by
          rw [hthree, zero_mul, zero_mul, zero_mul, hcube a, hcube b, hcube x]
          ring
    have hdiff : T3 a b c - T3 a b d = d - c := by
      rw [hT c, hT d]
      ring
    refine ⟨hT c, hdiff, ?_⟩
    calc
      (T3 a b c - T3 a b d) * (T3 a b c - T3 a b d) - q3 c d =
          1 - (3 : ZMod 3) * c * d := by
        simp only [hdiff, q3]
        ring
      _ = 1 := by simp [hthree]
