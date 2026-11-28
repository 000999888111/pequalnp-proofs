import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59108_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_59108_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_59108 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180272 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_59108_aux.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59108_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
