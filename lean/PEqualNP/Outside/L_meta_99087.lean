import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99087

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [14, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [17] }
  ],
  output := 18 }

end PEqualNP.Outside.L_meta_99087

theorem PEqualNP.Outside.L_meta_99087 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (217038230959363071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17053140164408822784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99087.witness, ?_, by decide, ?_, 18, 16, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99087.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99087.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
