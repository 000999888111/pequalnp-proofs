import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57534

open PEqualNP.CircuitLowerBounds

-- The four cross pairs between {0, 1} and {4, 5} share a product of two disjunctions.
-- Finite replay follows L_meta_24157 at f905501b9331dcbd2c13ef378b82a4ed0d9af733,
-- lean/PEqualNP/Outside/L_meta_24157.lean, adapted to this circuit and index set.
def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [8]⟩,
    ⟨.and, [3, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [11, 12]⟩,
    ⟨.or, [7, 10]⟩, ⟨.or, [13, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_57534

theorem PEqualNP.Outside.L_meta_57534 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409532 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57534.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57534.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
