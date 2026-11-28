import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58868

open PEqualNP.CircuitLowerBounds

-- The outputs are combined from three terms: exactly one of 0 and 1 with 3
-- absent, 3 alone, and the pair 2 and 4. The first two terms share 0 OR 1.
-- Finite replay follows lean/PEqualNP/Outside/L_meta_24157.lean at
-- bd70805876077b832308d0f5ae7500ae1b627dba, with the gate cases adapted.
def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩,
    ⟨.and, [6, 9]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [12, 5]⟩,
    ⟨.not, [13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [10, 15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_58868

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_meta_58868 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2166197 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58868.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58868.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
