import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59139

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 16]⟩,
    ⟨.and, [0, 17]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_59139

theorem PEqualNP.Outside.L_meta_59139 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374834 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59139.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59139.witness]
