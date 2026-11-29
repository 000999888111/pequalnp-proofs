import PEqualNP.Defs

-- L-clb-221 (lane O1): circuit found by exact SAT synthesis over the sixteen one-each inputs.

namespace PEqualNP.Outside.L_clb_221
open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [16, 20]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.and, [19, 23]⟩, ⟨GateOp.and, [14, 21]⟩, ⟨GateOp.or, [18, 25]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.or, [17, 26]⟩], 28⟩

end PEqualNP.Outside.L_clb_221

theorem PEqualNP.Outside.L_clb_221 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 21 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (13740 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((13740 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_221.C, by
    intro g hg
    simp only [PEqualNP.Outside.L_clb_221.C, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hg
    all_goals exact ⟨by simp, by simp⟩,
   by decide, by decide, 27, by decide, by decide, by decide⟩
