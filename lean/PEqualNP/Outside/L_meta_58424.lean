import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58424

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [13, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_58424

theorem PEqualNP.Outside.L_meta_58424 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147366 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58424.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58424.witness]
