import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99039

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [14, 15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [15] }
  ],
  output := 17 }

end PEqualNP.Outside.L_meta_99039

theorem PEqualNP.Outside.L_meta_99039 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (272014595583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446720711950772736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99039.witness, ?_, by decide, ?_, 17, 16, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99039.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99039.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
