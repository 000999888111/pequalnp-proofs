import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58453

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.and, [2, 2]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.and, [10, 0]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.and, [17, 13]⟩,
    ⟨GateOp.or, [16, 18]⟩
  ], 19⟩

end PEqualNP.Outside.L_meta_58453

theorem PEqualNP.Outside.L_meta_58453 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165046 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58453.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58453.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
