import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58554

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.or, [6, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_58554

open PEqualNP.Outside.L_meta_58554 in
theorem PEqualNP.Outside.L_meta_58554 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214968 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
