import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58471

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_58471

theorem PEqualNP.Outside.L_meta_58471 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180534 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58471.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58471.witness]
