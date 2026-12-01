import Mathlib

namespace PEqualNP.Outside.L_pcx_091

lemma shifted_polar (n : ℕ) (Q : QuadraticForm (ZMod 2) (Fin n → ZMod 2))
    (x u v : Fin n → ZMod 2) :
    Q (x + (u + v)) - Q (x + u) - Q (x + v) + Q x =
      QuadraticMap.polar Q u v := by
  have h := QuadraticMap.polar_add_right Q x u v
  simp only [QuadraticMap.polar] at h ⊢
  linear_combination h

lemma scalar_shift (n : ℕ) (Q : QuadraticForm (ZMod 2) (Fin n → ZMod 2))
    (x w : Fin n → ZMod 2) (a : ZMod 2) :
    Q (x + a • w) - Q x = a • (Q (x + w) - Q x) := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha with rfl | rfl <;> simp

end PEqualNP.Outside.L_pcx_091

theorem PEqualNP.Outside.L_pcx_091 :
∀ (n : ℕ) (Q : QuadraticForm (ZMod 2) (Fin n → ZMod 2)) (x0 : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)), (∃ (l : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ w ∈ W, Q (x0 + w) = l w + c) ↔ ∀ u ∈ W, ∀ v ∈ W, QuadraticMap.polar Q u v = 0 := by
  intro n Q x0 W
  constructor
  · rintro ⟨l, c, hl⟩ u hu v hv
    have h0 : Q x0 = c := by simpa using hl 0 W.zero_mem
    have h := L_pcx_091.shifted_polar n Q x0 u v
    rw [hl (u + v) (W.add_mem hu hv), hl u hu, hl v hv, h0, map_add] at h
    linear_combination -h
  · intro hp
    let f : W →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => Q (x0 + w) - Q x0
        map_add' := by
          intro u v
          change Q (x0 + ((u : Fin n → ZMod 2) + v)) - Q x0 =
            (Q (x0 + u) - Q x0) + (Q (x0 + v) - Q x0)
          have h := L_pcx_091.shifted_polar n Q x0 u v
          rw [hp u u.property v v.property] at h
          linear_combination h
        map_smul' := by
          intro a w
          exact L_pcx_091.scalar_shift n Q x0 w a }
    obtain ⟨l, hl⟩ := LinearMap.exists_extend f
    refine ⟨l, Q x0, ?_⟩
    intro w hw
    have h := LinearMap.congr_fun hl (⟨w, hw⟩ : W)
    change l w = Q (x0 + w) - Q x0 at h
    rw [h]
    exact (sub_add_cancel (Q (x0 + w)) (Q x0)).symm
