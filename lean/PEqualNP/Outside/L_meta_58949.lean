import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58949

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.and, [0, 16]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_58949

theorem PEqualNP.Outside.L_meta_58949 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375346 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58949.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58949.witness]
