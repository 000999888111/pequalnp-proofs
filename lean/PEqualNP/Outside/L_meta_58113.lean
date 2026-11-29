import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58113

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  { gates := [
      { op := GateOp.not, inputs := [0] },
      { op := GateOp.and, inputs := [5, 6] },
      { op := GateOp.or, inputs := [0, 1] },
      { op := GateOp.or, inputs := [3, 8] },
      { op := GateOp.or, inputs := [2, 9] },
      { op := GateOp.not, inputs := [10] },
      { op := GateOp.and, inputs := [4, 11] },
      { op := GateOp.and, inputs := [2, 9] },
      { op := GateOp.and, inputs := [3, 8] },
      { op := GateOp.or, inputs := [7, 12] },
      { op := GateOp.or, inputs := [13, 14] },
      { op := GateOp.or, inputs := [15, 16] },
      { op := GateOp.not, inputs := [17] }
    ],
    output := 18 }

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (6374579 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58113

theorem PEqualNP.Outside.L_meta_58113 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374579 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58113.wit, PEqualNP.Outside.L_meta_58113.wit_fanInTwo, by decide, PEqualNP.Outside.L_meta_58113.wit_eval⟩
