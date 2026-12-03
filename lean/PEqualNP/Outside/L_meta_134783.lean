import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_134783

-- The two terms are NOT (x₁ OR x₄) and x₁ AND (x₃ OR x₅ OR (x₀ AND x₂)).
private def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_134783

theorem PEqualNP.Outside.L_meta_134783 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 10 ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (14757451553099022259 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  let witness := PEqualNP.Outside.L_meta_134783.witness
  refine ⟨witness, ?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp [witness, PEqualNP.Outside.L_meta_134783.witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
