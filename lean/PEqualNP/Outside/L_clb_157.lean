import PEqualNP.Defs

-- L-clb-157 (lane O1): circuit found by exact SAT synthesis over the sixteen one-each inputs.

namespace PEqualNP.Outside.L_clb_157
open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_clb_157

theorem PEqualNP.Outside.L_clb_157 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 12 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (829 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((829 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_157.C, by
    intro g hg
    simp only [PEqualNP.Outside.L_clb_157.C, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hg
    all_goals exact ⟨by simp, by simp⟩,
   by decide, by decide, 17, by decide, by decide, by decide⟩
