import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58452

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_58452

theorem PEqualNP.Outside.L_meta_58452 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165043 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58452.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58452.witness]
