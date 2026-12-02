import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7323 : (let P5 (v : Fin 5 → ZMod 2) : ZMod 2 := v 0 + v 1 + v 2 + v 3 * v 4
let walsh5 (S : Finset (Fin 5)) (v : Fin 5 → ZMod 2) : ℚ :=
  Finset.prod S (fun k : Fin 5 => if v k = (1 : ZMod 2) then (-1 : ℚ) else (1 : ℚ))
let offsetWalsh5 (x : Fin 5 → ZMod 2) (S : Finset (Fin 5)) : ℚ :=
  (Finset.sum ((Finset.univ : Finset (Fin 5 → ZMod 2)).filter (fun f : Fin 5 → ZMod 2 => P5 f ≠ P5 x))
    (fun f : Fin 5 → ZMod 2 => walsh5 S (fun k : Fin 5 => f k + x k))) / (16 : ℚ)
let evalF2_5 (coeff : Finset (Fin 5) → ZMod 2) (v : Fin 5 → ZMod 2) : ZMod 2 :=
  Finset.sum (Finset.univ : Finset (Finset (Fin 5))) (fun T : Finset (Fin 5) =>
    coeff T * Finset.prod T (fun j : Fin 5 => v j))
(((Finset.univ : Finset (Fin 5 → ZMod 2)).filter (fun a : Fin 5 → ZMod 2 => P5 a = (0 : ZMod 2))).card = 16) ∧
(((Finset.univ : Finset (Fin 5 → ZMod 2)).filter (fun a : Fin 5 → ZMod 2 => P5 a = (1 : ZMod 2))).card = 16) ∧
(∀ x : Fin 5 → ZMod 2, ∀ U : Finset (Fin 5), (U.card = 1 ∨ U.card = 2) → offsetWalsh5 x U = (0 : ℚ)) ∧
(∀ x : Fin 5 → ZMod 2, ∀ V : Finset (Fin 5), V.card = 3 →
  (offsetWalsh5 x V = (-1 : ℚ) / 2 ∨ offsetWalsh5 x V = (0 : ℚ) ∨ offsetWalsh5 x V = (1 : ℚ) / 2)) ∧
(∀ b : ZMod 2, ∀ c : Finset (Fin 5) → ZMod 2,
  (∀ R : Finset (Fin 5), 1 < R.card → c R = (0 : ZMod 2)) →
  (∀ p : Fin 5 → ZMod 2, P5 p = b → evalF2_5 c p = (0 : ZMod 2)) →
  ∀ Q : Finset (Fin 5), c Q = (0 : ZMod 2)) ∧
(∀ b : ZMod 2, ∃ d : Finset (Fin 5) → ZMod 2,
  (∃ M : Finset (Fin 5), d M ≠ (0 : ZMod 2)) ∧
  (∀ R : Finset (Fin 5), 2 < R.card → d R = (0 : ZMod 2)) ∧
  (∀ p : Fin 5 → ZMod 2, P5 p = b → evalF2_5 d p = (0 : ZMod 2)))) := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro b c hc hp
    have hlin : ∀ p : Fin 5 → ZMod 2, (∑ T : Finset (Fin 5), c T * ∏ j ∈ T, p j) =
        c ∅ + c {0} * p 0 + c {1} * p 1 + c {2} * p 2 + c {3} * p 3 + c {4} * p 4 := by
      intro p
      have hsub : ({∅, {0}, {1}, {2}, {3}, {4}} : Finset (Finset (Fin 5))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Finset.prod_empty, Finset.prod_singleton, mul_one]
        ring
      · intro T _ hT
        have key : ∀ T : Finset (Fin 5), T ∉ ({∅, {0}, {1}, {2}, {3}, {4}} : Finset (Finset (Fin 5))) →
            1 < T.card := by decide
        rw [hc T (key T hT), zero_mul]
    have z : c ∅ = 0 ∧ c {0} = 0 ∧ c {1} = 0 ∧ c {2} = 0 ∧ c {3} = 0 ∧ c {4} = 0 := by
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl | rfl
      · have e1 := hp ![0, 0, 0, 0, 0] (by decide)
        have e2 := hp ![1, 1, 0, 0, 0] (by decide)
        have e3 := hp ![1, 0, 1, 0, 0] (by decide)
        have e4 := hp ![0, 0, 0, 1, 0] (by decide)
        have e5 := hp ![0, 0, 0, 0, 1] (by decide)
        have e6 := hp ![1, 0, 0, 1, 1] (by decide)
        rw [hlin] at e1 e2 e3 e4 e5 e6
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, mul_one, mul_zero, add_zero] at e1 e2 e3 e4 e5 e6
        revert e1 e2 e3 e4 e5 e6
        generalize c ∅ = a0
        generalize c {0} = a1
        generalize c {1} = a2
        generalize c {2} = a3
        generalize c {3} = a4
        generalize c {4} = a5
        revert a0 a1 a2 a3 a4 a5
        decide
      · have e1 := hp ![1, 0, 0, 0, 0] (by decide)
        have e2 := hp ![0, 1, 0, 0, 0] (by decide)
        have e3 := hp ![0, 0, 1, 0, 0] (by decide)
        have e4 := hp ![1, 0, 0, 1, 0] (by decide)
        have e5 := hp ![1, 0, 0, 0, 1] (by decide)
        have e6 := hp ![0, 0, 0, 1, 1] (by decide)
        rw [hlin] at e1 e2 e3 e4 e5 e6
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, mul_one, mul_zero, add_zero] at e1 e2 e3 e4 e5 e6
        revert e1 e2 e3 e4 e5 e6
        generalize c ∅ = a0
        generalize c {0} = a1
        generalize c {1} = a2
        generalize c {2} = a3
        generalize c {3} = a4
        generalize c {4} = a5
        revert a0 a1 a2 a3 a4 a5
        decide
    intro Q
    by_cases hQ : 1 < Q.card
    · exact hc Q hQ
    · have key : ∀ T : Finset (Fin 5), ¬ 1 < T.card →
          T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {3} ∨ T = {4} := by decide
      rcases key Q hQ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact z.1
      · exact z.2.1
      · exact z.2.2.1
      · exact z.2.2.2.1
      · exact z.2.2.2.2.1
      · exact z.2.2.2.2.2
  · intro b
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl | rfl
    · refine ⟨fun T => if T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {0, 3} ∨ T = {1, 3} ∨ T = {2, 3} then 1 else 0,
        ⟨{0}, by decide⟩, by decide, by decide +kernel⟩
    · refine ⟨fun T => if T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {3} ∨ T = {0, 3} ∨ T = {1, 3} ∨
        T = {2, 3} then 1 else 0, ⟨{0}, by decide⟩, by decide, by decide +kernel⟩
