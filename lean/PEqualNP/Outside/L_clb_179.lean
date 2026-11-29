import PEqualNP.Defs

-- L-clb-179 (lane O1): circuit found by exact SAT synthesis over the sixteen one-each inputs.

namespace PEqualNP.Outside.L_clb_179
open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.or, [14, 20]⟩, ⟨GateOp.and, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_clb_179

theorem PEqualNP.Outside.L_clb_179 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 16 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4397 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4397 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_179.C, by
    intro g hg
    simp only [PEqualNP.Outside.L_clb_179.C, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hg
    all_goals exact ⟨by simp, by simp⟩,
   by decide, by decide, 23, by decide, by decide, by decide⟩
