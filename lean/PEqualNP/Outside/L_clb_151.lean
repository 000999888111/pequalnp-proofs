import PEqualNP.Defs

-- L-clb-151 (lane O1): circuit found by exact SAT synthesis over the sixteen one-each inputs.

namespace PEqualNP.Outside.L_clb_151
open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.or, [11, 18]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [3, 22]⟩], 21⟩

end PEqualNP.Outside.L_clb_151

theorem PEqualNP.Outside.L_clb_151 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 16 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (363 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((363 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_151.C, by
    intro g hg
    simp only [PEqualNP.Outside.L_clb_151.C, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hg
    all_goals exact ⟨by simp, by simp⟩,
   by decide, by decide, 23, by decide, by decide, by decide⟩
