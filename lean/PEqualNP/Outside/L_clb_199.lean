import PEqualNP.Defs

-- L-clb-199 (lane O1): circuit found by exact SAT synthesis over the sixteen one-each inputs.

namespace PEqualNP.Outside.L_clb_199
open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.and, [4, 16]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.and, [15, 20]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [12, 19]⟩, ⟨GateOp.and, [5, 18]⟩, ⟨GateOp.or, [21, 24]⟩, ⟨GateOp.or, [22, 23]⟩], 25⟩

end PEqualNP.Outside.L_clb_199

theorem PEqualNP.Outside.L_clb_199 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 19 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4731 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4731 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_199.C, by
    intro g hg
    simp only [PEqualNP.Outside.L_clb_199.C, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hg
    all_goals exact ⟨by simp, by simp⟩,
   by decide, by decide, 26, by decide, by decide, by decide⟩
