import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139560

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩
  ], 9⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma sz : wit.size ≤ 4 := by decide

lemma vecEq (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 100000 in
lemma evAll : ∀ (v0 v1 v2 v3 v4 v5 : Bool),
    wit.eval (List.ofFn ![v0, v1, v2, v3, v4, v5]) = (11574438692158220970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![v0, v1, v2, v3, v4, v5]) := by
  decide +kernel

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574438692158220970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨wit, fan, sz, fun x => ?_⟩
  rw [vecEq x]
  exact evAll (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_139560

theorem PEqualNP.Outside.L_meta_139560 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574438692158220970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) :=
  PEqualNP.Outside.L_meta_139560.main
