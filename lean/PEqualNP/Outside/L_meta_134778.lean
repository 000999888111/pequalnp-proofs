import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_134778

private def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_134778

theorem PEqualNP.Outside.L_meta_134778 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 9 ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (11529392065829970124 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  let w := PEqualNP.Outside.L_meta_134778.witness
  refine ⟨w, ?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp [w, PEqualNP.Outside.L_meta_134778.witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
