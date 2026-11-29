import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_143
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [6, 9]⟩,
  ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [10, 11]⟩,
  ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [8, 12]⟩,
  ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [6, 17]⟩, ⟨GateOp.and, [18, 20]⟩], 21⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_clb_143

theorem PEqualNP.Outside.L_clb_143 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 14 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (310 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((310 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  refine ⟨PEqualNP.Outside.L_clb_143.C0, PEqualNP.Outside.L_clb_143.mono, by decide +kernel,
    by decide +kernel, 19, by decide +kernel, by decide +kernel, by decide +kernel⟩
