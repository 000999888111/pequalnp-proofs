import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58894

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [14, 12]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.and, [7, 16]⟩,
    ⟨GateOp.not, [17]⟩,
    ⟨GateOp.or, [11, 15]⟩,
    ⟨GateOp.and, [18, 19]⟩
  ], 20⟩

end PEqualNP.Outside.L_meta_58894

theorem PEqualNP.Outside.L_meta_58894 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181818 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58894.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58894.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
