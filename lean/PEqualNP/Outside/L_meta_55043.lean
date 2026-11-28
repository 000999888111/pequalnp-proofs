import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55043

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 15] }
  ],
  output := 16 }

end PEqualNP.Outside.L_meta_55043

theorem PEqualNP.Outside.L_meta_55043 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164512 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_55043.witness, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_55043.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
