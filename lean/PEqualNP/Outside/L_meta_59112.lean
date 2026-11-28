import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59112

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_59112

theorem PEqualNP.Outside.L_meta_59112 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180790 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59112.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59112.witness]
