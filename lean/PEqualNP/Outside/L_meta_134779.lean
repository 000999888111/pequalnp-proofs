import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_134779

-- With inputs a through f in order, this computes
-- (d AND (c OR e)) OR ((d OR (b AND f)) AND NOT (a AND d)).
private def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 8]⟩,
    ⟨.and, [0, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_134779

theorem PEqualNP.Outside.L_meta_134779 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 9 ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (18432377635720983808 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  let w := PEqualNP.Outside.L_meta_134779.witness
  refine ⟨w, ?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp [w, PEqualNP.Outside.L_meta_134779.witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
