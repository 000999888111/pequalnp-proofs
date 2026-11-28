import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57757.Helpers

open PEqualNP.CircuitLowerBounds

/-- On the promised rows, exactly one of the groups `{0,1,2}` and `{3}`
    is active, or both inputs 4 and 5 are active. -/
def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [7, 3]⟩,
    ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_57757.Helpers

theorem PEqualNP.Outside.L_meta_57757 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 12 ∧ ∀ i j : Fin 6,
      C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (551767479 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57757.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_57757.Helpers.witness]
