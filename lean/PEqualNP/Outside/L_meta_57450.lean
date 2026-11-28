import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57450_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_57450_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_57450 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311732 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57450_aux.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57450_aux.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
