import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58859

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_58859

theorem PEqualNP.Outside.L_meta_58859 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164645 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58859.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58859.witness]
