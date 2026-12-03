import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132456
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [11]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (4105304805401471144 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_132456

open PEqualNP.Outside.L_meta_132456 in
theorem PEqualNP.Outside.L_meta_132456 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4105304805401471144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
