import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98983

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 16] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 17] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [18] }
  ],
  output := 20 }

end PEqualNP.Outside.L_meta_98983

theorem PEqualNP.Outside.L_meta_98983 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (17767279500402687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374386239965949610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98983.witness, ?_, by decide, ?_, 20, 19, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98983.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_98983.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
