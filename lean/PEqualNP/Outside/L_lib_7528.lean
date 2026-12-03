import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7528

theorem key : ∀ (d5 l5 : ZMod 5) (d7 l7 : ZMod 7), l5 ≠ 0 → l7 ≠ 0 →
    ∃ m : Fin 3, d5 + 2 * l5 * (2 + ((m.val : ℕ) : ZMod 5)) ≠ 0 ∧
      d7 + 2 * l7 * (2 + ((m.val : ℕ) : ZMod 7)) ≠ 0 := by
  decide

theorem unit_of_coprime (l p : ℕ) [NeZero p] (hpc : ¬ Nat.Coprime p 35) (h : Nat.Coprime l 35) :
    (l : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact hpc (Nat.Coprime.coprime_dvd_left h0 h)

end PEqualNP.Outside.L_lib_7528

theorem PEqualNP.Outside.L_lib_7528 : (let avoids := fun (D : ℤ) (l m : ℕ) =>
  let v : ℤ := D + 2 * (l : ℤ) * (2 + (m : ℤ))
  (v : ZMod 5) ≠ 0 ∧ (v : ZMod 7) ≠ 0
(∀ (D : ℤ) (l : ℕ), 0 < l → Nat.Coprime l 35 →
  ∃ m : ℕ, m ≤ 2 ∧ avoids D l m) ∧
((5 : ℕ) ≤ 6 ∧ (3 : ℕ) ∣ 6 ∧ Nat.Coprime 6 35 ∧
  (∀ m : ℕ, m ≤ 1 → ¬ avoids 6 6 m) ∧ avoids 6 6 2)) := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide, ?_, by decide⟩
  · intro D l _ hc
    obtain ⟨m, h5, h7⟩ := PEqualNP.Outside.L_lib_7528.key (D : ZMod 5) (l : ZMod 5) (D : ZMod 7) (l : ZMod 7)
      (PEqualNP.Outside.L_lib_7528.unit_of_coprime l 5 (by decide) hc)
      (PEqualNP.Outside.L_lib_7528.unit_of_coprime l 7 (by decide) hc)
    refine ⟨m.val, by omega, ?_, ?_⟩
    · push_cast; exact h5
    · push_cast; exact h7
  · intro m hm
    interval_cases m <;> decide
