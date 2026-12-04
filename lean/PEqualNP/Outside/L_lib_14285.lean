import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_14285_aux

theorem fix3 : ∀ a b : ZMod 3, 2 * b - a = a ↔ a = b := by decide

theorem inin : ∀ a b c d e : ZMod 3, c - d = -e → b - a + e ≠ 0 → (2 * c - b) - (2 * d - a) + e ≠ 0 := by decide

theorem inout : ∀ a b d e : ZMod 3, (a ≠ d ∧ b = d - e) → b - (2 * d - a) + e ≠ 0 := by decide

theorem outin : ∀ a b c e : ZMod 3, (b ≠ c ∧ a = c + e) → (2 * c - b) - a + e ≠ 0 := by decide

end PEqualNP.Outside.L_lib_14285_aux

theorem PEqualNP.Outside.L_lib_14285 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → ZMod 3)
  (S : Finset (Fin n)) (f k : Fin n → ZMod 3),
  (∀ u v : Fin n, adj u v = true → u ∈ S → v ∈ S → k v - k u = -w u v) →
  (∀ u v : Fin n, adj u v = true → u ∈ S → v ∉ S → f u ≠ k u ∧ f v = k u - w u v) →
  (∀ u v : Fin n, adj u v = true → u ∉ S → v ∈ S → f v ≠ k v ∧ f u = k v + w u v) →
  let g : Fin n → ZMod 3 := fun u => if u ∈ S then 2 * k u - f u else f u;
  (∀ u : Fin n, g u = f u ↔ u ∉ S ∨ f u = k u) ∧
  (∀ u v : Fin n, adj u v = true →
    (f v - f u + w u v ≠ 0 → g v - g u + w u v ≠ 0)) := by
  intro n adj w S f k hin hout hinc g
  have hg : ∀ x, g x = if x ∈ S then 2 * k x - f x else f x := fun x => rfl
  refine ⟨?_, ?_⟩
  · intro u
    rw [hg]
    by_cases hu : u ∈ S
    · rw [if_pos hu]
      simp only [hu, not_true_eq_false, false_or]
      exact PEqualNP.Outside.L_lib_14285_aux.fix3 _ _
    · rw [if_neg hu]
      exact ⟨fun _ => Or.inl hu, fun _ => rfl⟩
  · intro u v huv hne
    rw [hg, hg]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · rw [if_pos hu, if_pos hv]
      exact PEqualNP.Outside.L_lib_14285_aux.inin _ _ _ _ _ (hin u v huv hu hv) hne
    · rw [if_pos hu, if_neg hv]
      exact PEqualNP.Outside.L_lib_14285_aux.inout _ _ _ _ (hout u v huv hu hv)
    · rw [if_neg hu, if_pos hv]
      exact PEqualNP.Outside.L_lib_14285_aux.outin _ _ _ _ (hinc u v huv hu hv)
    · rw [if_neg hu, if_neg hv]
      exact hne
