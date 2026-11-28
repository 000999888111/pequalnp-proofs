import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58068_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [8, 15]⟩], 16⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_58068_aux

theorem PEqualNP.Outside.L_meta_58068 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4295100 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58068_aux.witness, PEqualNP.Outside.L_meta_58068_aux.fan, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
