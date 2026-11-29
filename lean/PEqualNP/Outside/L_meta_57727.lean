import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57727

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 15] }
  ],
  output := 17 }

end PEqualNP.Outside.L_meta_57727

theorem PEqualNP.Outside.L_meta_57727 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007295 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57727.witness, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_57727.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
