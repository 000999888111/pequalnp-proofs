import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59218

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_59218

theorem PEqualNP.Outside.L_meta_59218 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860855 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59218.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59218.witness]
