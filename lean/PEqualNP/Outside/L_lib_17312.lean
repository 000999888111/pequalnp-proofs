import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17312
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (8574976837702676480 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_lib_17312

open PEqualNP.Outside.L_lib_17312 in
theorem PEqualNP.Outside.L_lib_17312 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574976837702676480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    exact checkRows _ _ _ _ _ _
