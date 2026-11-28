import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58075_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.or, [10, 17]⟩], 18⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_58075_aux

theorem PEqualNP.Outside.L_meta_58075 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311229 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58075_aux.witness, PEqualNP.Outside.L_meta_58075_aux.fan, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
