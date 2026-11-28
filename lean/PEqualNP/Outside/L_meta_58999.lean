import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58999

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.or, [6, 17]⟩,
    ⟨.not, [18]⟩], 19⟩

private lemma replay : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (270583988 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58999

theorem PEqualNP.Outside.L_meta_58999 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583988 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58999.witness, ?_, ?_, PEqualNP.Outside.L_meta_58999.replay⟩
  · simp [PEqualNP.Outside.L_meta_58999.witness, PEqualNP.MetaComplexity.FanInTwo]
  · decide
