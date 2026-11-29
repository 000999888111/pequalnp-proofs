import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_183 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 17 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4459 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4459 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 4]⟩,
      ⟨.or, [0, 6]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.or, [5, 7]⟩,
      ⟨.or, [5, 9]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.or, [1, 6]⟩,
      ⟨.or, [4, 11]⟩,
      ⟨.or, [11, 14]⟩,
      ⟨.and, [10, 15]⟩,
      ⟨.and, [10, 14]⟩,
      ⟨.or, [13, 18]⟩,
      ⟨.or, [1, 17]⟩,
      ⟨.and, [4, 13]⟩,
      ⟨.and, [12, 20]⟩,
      ⟨.and, [16, 19]⟩,
      ⟨.or, [21, 22]⟩], 24⟩
  refine ⟨C, ?_, by decide, by decide, 23, by decide, by decide, by decide⟩
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩
