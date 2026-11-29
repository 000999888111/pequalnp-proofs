import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58051_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.or, [9, 17]⟩], 18⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_58051_aux

theorem PEqualNP.Outside.L_meta_58051 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297150 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58051_aux.witness, PEqualNP.Outside.L_meta_58051_aux.fan, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
