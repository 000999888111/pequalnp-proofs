import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58838

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [2, 3] },
      { op := GateOp.or, inputs := [4, 6] },
      { op := GateOp.not, inputs := [7] },
      { op := GateOp.and, inputs := [1, 8] },
      { op := GateOp.or, inputs := [0, 1] },
      { op := GateOp.not, inputs := [10] },
      { op := GateOp.or, inputs := [4, 5] },
      { op := GateOp.and, inputs := [12, 11] },
      { op := GateOp.and, inputs := [0, 6] },
      { op := GateOp.and, inputs := [2, 3] },
      { op := GateOp.or, inputs := [9, 13] },
      { op := GateOp.or, inputs := [14, 15] },
      { op := GateOp.or, inputs := [16, 17] },
      { op := GateOp.not, inputs := [18] }
    ],
    output := 19 }

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2115377 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58838

theorem PEqualNP.Outside.L_meta_58838 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115377 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58838.wit, PEqualNP.Outside.L_meta_58838.wit_fanInTwo, by decide, PEqualNP.Outside.L_meta_58838.wit_eval⟩
