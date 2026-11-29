import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_147_aux

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  { gates := [
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [3, 16]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [9, 15]⟩,
    ⟨GateOp.and, [17, 21]⟩
    ],
    output := 22 }

end PEqualNP.Outside.L_clb_147_aux

theorem PEqualNP.Outside.L_clb_147 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (318 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((318 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  refine ⟨PEqualNP.Outside.L_clb_147_aux.witness, ?_, by decide, by decide, 20, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_clb_147_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u v; fin_cases u <;> fin_cases v <;> decide
