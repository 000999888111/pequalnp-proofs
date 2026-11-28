import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58448.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.or, [6, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_58448.Helpers

theorem PEqualNP.Outside.L_meta_58448 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 14 ∧ ∀ i j : Fin 6,
      C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (2164904 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58448.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58448.Helpers.witness]
