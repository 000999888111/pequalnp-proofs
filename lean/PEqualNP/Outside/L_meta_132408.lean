import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132408
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [9, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (13975093031975616512 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_132408

open PEqualNP.Outside.L_meta_132408 in
theorem PEqualNP.Outside.L_meta_132408 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13975093031975616512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
