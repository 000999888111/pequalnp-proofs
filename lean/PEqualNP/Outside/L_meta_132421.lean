import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132421
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (70951111678199944 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_132421

open PEqualNP.Outside.L_meta_132421 in
theorem PEqualNP.Outside.L_meta_132421 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70951111678199944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
