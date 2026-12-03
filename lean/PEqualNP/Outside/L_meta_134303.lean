import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134303
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (2522807208629174186 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134303

open PEqualNP.Outside.L_meta_134303 in
theorem PEqualNP.Outside.L_meta_134303 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2522807208629174186 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
