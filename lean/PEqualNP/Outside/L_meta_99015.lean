import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99015

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [14, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 16] }
  ],
  output := 15 }

end PEqualNP.Outside.L_meta_99015

theorem PEqualNP.Outside.L_meta_99015 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (844437818398071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18445899618711284360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99015.witness, ?_, by decide, ?_, 15, 17, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99015.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99015.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
