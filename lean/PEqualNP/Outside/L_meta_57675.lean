import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57675

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 16] }
  ],
  output := 17 }

end PEqualNP.Outside.L_meta_57675

theorem PEqualNP.Outside.L_meta_57675 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699959 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57675.witness, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_57675.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
