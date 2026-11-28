import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58908

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.and, [12, 9]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [18, 16]⟩
  ], 20⟩

end PEqualNP.Outside.L_meta_58908

theorem PEqualNP.Outside.L_meta_58908 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182714 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58908.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58908.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
