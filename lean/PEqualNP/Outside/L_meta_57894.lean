import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57894

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_57894

theorem PEqualNP.Outside.L_meta_57894 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164533 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57894.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_57894.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
