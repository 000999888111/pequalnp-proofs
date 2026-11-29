import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58299

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [13, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_58299

theorem PEqualNP.Outside.L_meta_58299 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274843694 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58299.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58299.witness]
