import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59086_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def circ : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 4] },
      { op := GateOp.or, inputs := [2, 5] },
      { op := GateOp.or, inputs := [3, 6] },
      { op := GateOp.and, inputs := [4, 7] },
      { op := GateOp.or, inputs := [5, 8] },
      { op := GateOp.or, inputs := [3, 9] },
      { op := GateOp.or, inputs := [2, 10] },
      { op := GateOp.and, inputs := [6, 11] },
      { op := GateOp.not, inputs := [13] },
      { op := GateOp.or, inputs := [2, 13] },
      { op := GateOp.and, inputs := [12, 14] },
      { op := GateOp.and, inputs := [0, 16] },
      { op := GateOp.or, inputs := [8, 17] },
      { op := GateOp.or, inputs := [15, 18] },
      { op := GateOp.and, inputs := [14, 19] }],
    output := 20 }

theorem circ_ok : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_59086_aux

theorem PEqualNP.Outside.L_meta_59086 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104958 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_59086_aux.circ, PEqualNP.Outside.L_meta_59086_aux.circ_ok, by decide, by decide +kernel⟩
