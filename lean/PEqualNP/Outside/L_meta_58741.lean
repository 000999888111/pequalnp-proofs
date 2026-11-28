import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58741

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_58741

set_option maxRecDepth 8000 in
theorem PEqualNP.Outside.L_meta_58741 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716604 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58741.witness, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58741.witness,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide +kernel
