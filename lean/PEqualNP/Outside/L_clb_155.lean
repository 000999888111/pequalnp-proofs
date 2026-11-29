import PEqualNP.Defs

-- L-clb-155 (lane O1): circuit found by exact SAT synthesis over the sixteen one-each inputs.

namespace PEqualNP.Outside.L_clb_155
open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [14, 20]⟩, ⟨GateOp.or, [17, 18]⟩], 21⟩

end PEqualNP.Outside.L_clb_155

theorem PEqualNP.Outside.L_clb_155 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (382 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((382 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_155.C, by
    intro g hg
    simp only [PEqualNP.Outside.L_clb_155.C, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hg
    all_goals exact ⟨by simp, by simp⟩,
   by decide, by decide, 22, by decide, by decide, by decide⟩
