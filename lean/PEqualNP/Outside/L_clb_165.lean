import PEqualNP.Defs

-- L-clb-165 (lane O1): circuit found by exact SAT synthesis over the sixteen one-each inputs.

namespace PEqualNP.Outside.L_clb_165
open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [10, 18]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [16, 21]⟩, ⟨GateOp.or, [19, 22]⟩], 23⟩

end PEqualNP.Outside.L_clb_165

theorem PEqualNP.Outside.L_clb_165 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 16 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (858 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((858 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_165.C, by
    intro g hg
    simp only [PEqualNP.Outside.L_clb_165.C, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hg
    all_goals exact ⟨by simp, by simp⟩,
   by decide, by decide, 20, by decide, by decide, by decide⟩
