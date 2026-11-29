import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_141_aux

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  { gates := [
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [9, 14]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [15, 19]⟩
    ],
    output := 21 }

end PEqualNP.Outside.L_clb_141_aux

theorem PEqualNP.Outside.L_clb_141 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 14 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (300 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((300 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  refine ⟨PEqualNP.Outside.L_clb_141_aux.witness, ?_, by decide, by decide, 20, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_clb_141_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u v; fin_cases u <;> fin_cases v <;> decide
