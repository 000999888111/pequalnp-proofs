import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58528

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [8, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_58528

open PEqualNP.Outside.L_meta_58528 in
theorem PEqualNP.Outside.L_meta_58528 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182712 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
