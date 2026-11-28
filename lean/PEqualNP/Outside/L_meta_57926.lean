import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57926

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [2, 4] },
      { op := GateOp.or, inputs := [5, 6] },
      { op := GateOp.or, inputs := [1, 7] },
      { op := GateOp.not, inputs := [8] },
      { op := GateOp.and, inputs := [3, 9] },
      { op := GateOp.not, inputs := [1] },
      { op := GateOp.and, inputs := [0, 11] },
      { op := GateOp.and, inputs := [1, 7] },
      { op := GateOp.and, inputs := [2, 4] },
      { op := GateOp.or, inputs := [10, 12] },
      { op := GateOp.or, inputs := [13, 14] },
      { op := GateOp.or, inputs := [15, 16] }
    ],
    output := 17 }

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2166077 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57926

theorem PEqualNP.Outside.L_meta_57926 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2166077 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57926.wit, PEqualNP.Outside.L_meta_57926.wit_fanInTwo, by decide, PEqualNP.Outside.L_meta_57926.wit_eval⟩
