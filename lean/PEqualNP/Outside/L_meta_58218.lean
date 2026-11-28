import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58218

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.and, [6, 9]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [7, 14]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [17, 11]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_58218

theorem PEqualNP.Outside.L_meta_58218 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551341 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58218.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58218.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
