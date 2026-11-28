import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58629

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_58629

theorem PEqualNP.Outside.L_meta_58629 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409271 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58629.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58629.witness]
