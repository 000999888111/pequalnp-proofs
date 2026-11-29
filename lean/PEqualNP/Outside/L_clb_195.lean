import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_195.Helpers

open PEqualNP.CircuitLowerBounds

-- one AND/OR circuit with the mask on its output wire and the complement on wire 25 (search: tools/promc2.c)
def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [9, 17]⟩, ⟨.or, [18, 17]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [21, 14]⟩, ⟨.and, [20, 22]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [23, 24]⟩], 16⟩

end PEqualNP.Outside.L_clb_195.Helpers

theorem PEqualNP.Outside.L_clb_195 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 18 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4701 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4701 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_195.Helpers.circuit, ?_, by decide, by decide, 25, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_clb_195.Helpers.circuit]
