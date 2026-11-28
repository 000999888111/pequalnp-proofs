import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58229

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_58229

open PEqualNP.Outside.L_meta_58229 in
theorem PEqualNP.Outside.L_meta_58229 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583214 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
