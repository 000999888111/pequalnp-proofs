import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58746

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [12, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_58746

theorem PEqualNP.Outside.L_meta_58746 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274843950 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58746.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58746.witness]
