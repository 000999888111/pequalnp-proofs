import Mathlib

theorem PEqualNP.Outside.L_lib_7584 :
    ∀ (p n : ℕ), Nat.Prime p →
      ∀ (c0 : ZMod p) (c : Fin n → ZMod p),
        let L : MvPolynomial (Fin n) (ZMod p) :=
          MvPolynomial.C c0 +
            Finset.univ.sum (fun i : Fin n => MvPolynomial.C (c i) * MvPolynomial.X i)
        L ^ p - L =
        Finset.univ.sum (fun i : Fin n =>
          MvPolynomial.C (c i) * (MvPolynomial.X i ^ p - MvPolynomial.X i)) := by
  intro p n hp c0 c
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let C : ZMod p →+* MvPolynomial (Fin n) (ZMod p) := MvPolynomial.C
  let X : Fin n → MvPolynomial (Fin n) (ZMod p) := MvPolynomial.X
  have hC (a : ZMod p) : C a ^ p = C a := by
    rw [← map_pow, ZMod.pow_card]
  change (C c0 + ∑ i : Fin n, C (c i) * X i) ^ p -
    (C c0 + ∑ i : Fin n, C (c i) * X i) =
      ∑ i : Fin n, C (c i) * (X i ^ p - X i)
  rw [add_pow_char, sum_pow_char]
  simp only [mul_pow, hC, add_sub_add_left_eq_sub, mul_sub, Finset.sum_sub_distrib]
