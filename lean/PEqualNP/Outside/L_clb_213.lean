import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_213

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [7, 6]⟩,
    ⟨.and, [9, 11]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [8, 14]⟩,
    ⟨.or, [12, 15]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [2, 18]⟩,
    ⟨.or, [6, 9]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [5, 21]⟩, ⟨.or, [0, 22]⟩,
    ⟨.and, [19, 23]⟩], 24⟩

end PEqualNP.Outside.L_clb_213

open PEqualNP.Outside.L_clb_213

theorem PEqualNP.Outside.L_clb_213 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 17 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4973 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4973 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  refine ⟨witness, ?_, by decide, by decide, 16, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, witness]
