import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58426

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [15, 17]⟩
  ], 19⟩

end PEqualNP.Outside.L_meta_58426

theorem PEqualNP.Outside.L_meta_58426 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147508 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58426.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58426.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
