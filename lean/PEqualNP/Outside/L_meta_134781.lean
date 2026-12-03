import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_134781

-- The two cofactors at input 1 are x₀ ∨ x₃ and (x₀ ∧ x₄) ∨ (x₂ ∧ x₅).
private def witness : Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [8, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_134781

theorem PEqualNP.Outside.L_meta_134781 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 9 ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (18152589403206857506 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  let C := PEqualNP.Outside.L_meta_134781.witness
  refine ⟨C, ?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp [C, PEqualNP.Outside.L_meta_134781.witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
