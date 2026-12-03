import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134341
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (13810920617174384588 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134341

open PEqualNP.Outside.L_meta_134341 in
theorem PEqualNP.Outside.L_meta_134341 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13810920617174384588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
