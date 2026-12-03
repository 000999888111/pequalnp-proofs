import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132438
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (14846959131152080213 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_132438

open PEqualNP.Outside.L_meta_132438 in
theorem PEqualNP.Outside.L_meta_132438 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14846959131152080213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
