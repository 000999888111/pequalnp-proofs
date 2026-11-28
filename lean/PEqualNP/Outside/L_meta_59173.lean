import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59173

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_59173

theorem PEqualNP.Outside.L_meta_59173 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649406 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59173.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59173.witness]
