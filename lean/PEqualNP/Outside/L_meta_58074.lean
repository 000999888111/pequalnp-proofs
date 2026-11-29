import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58074_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_58074_aux

theorem PEqualNP.Outside.L_meta_58074 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311227 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58074_aux.witness, PEqualNP.Outside.L_meta_58074_aux.fan, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
