import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134478
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (71963589010762368 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134478

open PEqualNP.Outside.L_meta_134478 in
theorem PEqualNP.Outside.L_meta_134478 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71963589010762368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
