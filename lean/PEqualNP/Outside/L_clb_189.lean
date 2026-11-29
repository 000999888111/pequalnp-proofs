import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_189 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 19 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4683 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4683 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := {
    gates := [
      ⟨.or, [0, 2]⟩,
      ⟨.and, [0, 7]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [5, 8]⟩,
      ⟨.or, [0, 3]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [11, 13]⟩,
      ⟨.or, [10, 14]⟩, ⟨.or, [9, 15]⟩,
      ⟨.or, [3, 8]⟩, ⟨.and, [6, 17]⟩,
      ⟨.or, [1, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [19, 20]⟩,
      ⟨.or, [1, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [22, 23]⟩,
      ⟨.or, [21, 24]⟩, ⟨.or, [18, 25]⟩]
    output := 16 }
  refine ⟨C, ?_, by decide, by decide, 26, by decide, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  all_goals unfold PEqualNP.Represents.Represents; decide +kernel
