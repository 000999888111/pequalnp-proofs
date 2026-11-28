import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_56178

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [13, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_56178

theorem PEqualNP.Outside.L_meta_56178 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274911039 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_56178.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_56178.witness]
