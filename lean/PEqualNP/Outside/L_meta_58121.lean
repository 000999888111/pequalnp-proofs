import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58121

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 8]⟩,
    ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [5]⟩, ⟨.and, [11, 12]⟩,
    ⟨.or, [4, 5]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_58121

-- Finite-check pattern adapted from lean/PEqualNP/Outside/L_meta_24157.lean
-- at 60bc67c6749d4a659b881e615264cde76724830b, using a new circuit and table.
theorem PEqualNP.Outside.L_meta_58121 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375350 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58121.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58121.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
