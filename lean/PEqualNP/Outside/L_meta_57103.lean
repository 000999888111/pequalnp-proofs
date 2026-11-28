import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57103_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_57103_aux

theorem PEqualNP.Outside.L_meta_57103 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181817 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57103_aux.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57103_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
