import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57652

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.not, [16]⟩], 17⟩

end PEqualNP.Outside.L_meta_57652

open PEqualNP.Outside.L_meta_57652 in
theorem PEqualNP.Outside.L_meta_57652 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650300 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
