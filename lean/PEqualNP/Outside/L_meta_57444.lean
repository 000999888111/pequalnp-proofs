import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57444

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_57444

theorem PEqualNP.Outside.L_meta_57444 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311484 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57444.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_57444.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
