import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134413
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (15128647504218783744 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134413

open PEqualNP.Outside.L_meta_134413 in
theorem PEqualNP.Outside.L_meta_134413 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15128647504218783744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
) := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    exact checkRows _ _ _ _ _ _
