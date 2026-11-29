import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58217.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.not, [17]⟩], 18⟩

end PEqualNP.Outside.L_meta_58217.Helpers

theorem PEqualNP.Outside.L_meta_58217 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 13 ∧ ∀ i j : Fin 6,
      C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (270551335 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58217.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58217.Helpers.witness]
