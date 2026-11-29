import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_215
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [6, 16]⟩, ⟨GateOp.and, [17, 9]⟩, ⟨GateOp.or, [18, 11]⟩, ⟨GateOp.and, [17, 8]⟩, ⟨GateOp.or, [20, 12]⟩, ⟨GateOp.or, [15, 21]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.or, [19, 23]⟩], 22⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_clb_215

theorem PEqualNP.Outside.L_clb_215 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 17 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4974 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4974 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  refine ⟨PEqualNP.Outside.L_clb_215.C0, PEqualNP.Outside.L_clb_215.mono, by decide +kernel,
    by decide +kernel, 24, by decide +kernel, by decide +kernel, by decide +kernel⟩
