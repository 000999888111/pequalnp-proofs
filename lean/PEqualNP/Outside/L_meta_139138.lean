import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139138

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 11]⟩
  ], 16⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma sz : wit.size ≤ 11 := by decide

lemma vecEq (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 100000 in
lemma evAll : ∀ (v0 v1 v2 v3 v4 v5 : Bool),
    wit.eval (List.ofFn ![v0, v1, v2, v3, v4, v5]) = (12659547835633562368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![v0, v1, v2, v3, v4, v5]) := by
  decide +kernel

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659547835633562368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  refine ⟨wit, fan, sz, fun x => ?_⟩
  rw [vecEq x]
  exact evAll (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_139138

theorem PEqualNP.Outside.L_meta_139138 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659547835633562368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) :=
  PEqualNP.Outside.L_meta_139138.main
