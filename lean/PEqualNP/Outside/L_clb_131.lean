import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_131.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [6, 18]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.or, [19, 22]⟩,
    ⟨.or, [17, 23]⟩
  ], 16⟩

end PEqualNP.Outside.L_clb_131.Helpers

theorem PEqualNP.Outside.L_clb_131 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 18 ∧ C.output < 8 + C.size ∧
      ∃ j : ℕ, j < 8 + C.size ∧
        PEqualNP.Represents.Represents (fun u v : Fin 4 => (4699 : ℕ).testBit (4 * u.val + v.val)) C ∧
        PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4699 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_131.Helpers.witness, ?_, by decide, by decide, 24, by decide, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_clb_131.Helpers.witness]
  · unfold PEqualNP.Represents.Represents
    decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
