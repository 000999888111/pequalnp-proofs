import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58036

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [8, 0]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [6, 11]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [10, 13]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.or, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_58036

theorem PEqualNP.Outside.L_meta_58036 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214586 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58036.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58036.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
