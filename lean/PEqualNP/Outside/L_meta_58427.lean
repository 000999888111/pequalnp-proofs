import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58427

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [8, 2]⟩,
    ⟨GateOp.and, [10, 1]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [10, 0]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [17, 18]⟩
  ], 19⟩

end PEqualNP.Outside.L_meta_58427

theorem PEqualNP.Outside.L_meta_58427 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147516 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58427.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58427.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
