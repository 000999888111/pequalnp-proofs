import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57474

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [9, 0]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.and, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_57474

theorem PEqualNP.Outside.L_meta_57474 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345534 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57474.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_57474.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
