import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59264

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 18]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [17, 20]⟩,
    ⟨.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_59264

theorem PEqualNP.Outside.L_meta_59264 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182326 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59264.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59264.witness]
