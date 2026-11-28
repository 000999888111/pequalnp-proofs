import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58856

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_58856

theorem PEqualNP.Outside.L_meta_58856 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164150 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58856.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58856.witness]
