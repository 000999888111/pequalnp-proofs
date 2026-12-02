import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

namespace PEqualNP.Outside.L_lib_7498

private lemma leftTranslateIndependent {G : Type} [Group G] [DecidableEq G]
    {adj : G → G → Prop} {I : Finset G}
    (invariant : ∀ g u v : G, adj u v → adj (g * u) (g * v))
    (independent : ∀ u ∈ I, ∀ v ∈ I, ¬adj u v) (g : G) :
    ∀ x ∈ I.image (g * ·), ∀ y ∈ I.image (g * ·), ¬adj x y := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  apply independent u hu v hv
  simpa only [← mul_assoc, inv_mul_cancel, one_mul] using
    invariant g⁻¹ (g * u) (g * v) hxy

end PEqualNP.Outside.L_lib_7498

theorem PEqualNP.Outside.L_lib_7498 : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
  (adj : G → G → Prop) (I : Finset G) (a : G → ℚ) (b : ℚ),
  (∀ g u v : G, adj u v → adj (g * u) (g * v)) →
  (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) →
  3 * I.card = Fintype.card G →
  (∀ J : Finset G, (∀ u ∈ J, ∀ v ∈ J, ¬adj u v) → J.sum a ≤ b) →
  (1 / 3 : ℚ) * Finset.univ.sum a ≤ b := by
  intro G _ _ _ adj I a b invariant independent card_eq bound
  have translate_bound (g : G) : I.sum (fun u => a (g * u)) ≤ b := by
    rw [← Finset.sum_image (mul_right_injective g).injOn]
    exact bound _ (PEqualNP.Outside.L_lib_7498.leftTranslateIndependent invariant independent g)
  have right_sum (u : G) :
      Finset.univ.sum (fun g : G => a (g * u)) = Finset.univ.sum a :=
    Fintype.sum_equiv (Equiv.mulRight u) _ a (fun _ => rfl)
  have total_bound :
      (I.card : ℚ) * Finset.univ.sum a ≤ (Fintype.card G : ℚ) * b := by
    calc
      (I.card : ℚ) * Finset.univ.sum a =
          I.sum (fun u => Finset.univ.sum (fun g : G => a (g * u))) := by
        simp only [right_sum, Finset.sum_const, nsmul_eq_mul]
      _ = Finset.univ.sum (fun g => I.sum (fun u => a (g * u))) := Finset.sum_comm
      _ ≤ (Finset.univ : Finset G).sum (fun _ => b) :=
        Finset.sum_le_sum (fun g _ => translate_bound g)
      _ = (Fintype.card G : ℚ) * b := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have card_eq_rat : 3 * (I.card : ℚ) = (Fintype.card G : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℚ)) card_eq
  have density : (Fintype.card G : ℚ) / 3 = (I.card : ℚ) := by
    apply (div_eq_iff (by decide : (3 : ℚ) ≠ 0)).2
    rw [mul_comm, card_eq_rat]
  have card_pos : 0 < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ card_pos).mp
  rw [← mul_assoc, ← mul_div_assoc, mul_one, density]
  exact total_bound
