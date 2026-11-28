import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59093

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 16]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [17, 19]⟩,
    ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_59093

theorem PEqualNP.Outside.L_meta_59093 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114598 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59093.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59093.witness]
