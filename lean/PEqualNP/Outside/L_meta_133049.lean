import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133049
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [6]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (14609900129700850210 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_133049

open PEqualNP.Outside.L_meta_133049 in
theorem PEqualNP.Outside.L_meta_133049 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14609900129700850210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
