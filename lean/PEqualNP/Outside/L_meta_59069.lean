import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59069_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def circ : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 4] },
      { op := GateOp.or, inputs := [1, 5] },
      { op := GateOp.and, inputs := [0, 7] },
      { op := GateOp.and, inputs := [4, 7] },
      { op := GateOp.or, inputs := [8, 9] },
      { op := GateOp.or, inputs := [2, 10] },
      { op := GateOp.or, inputs := [3, 11] },
      { op := GateOp.or, inputs := [5, 11] },
      { op := GateOp.and, inputs := [4, 12] },
      { op := GateOp.or, inputs := [6, 12] },
      { op := GateOp.or, inputs := [3, 14] },
      { op := GateOp.not, inputs := [15] },
      { op := GateOp.and, inputs := [13, 16] },
      { op := GateOp.or, inputs := [17, 18] },
      { op := GateOp.not, inputs := [19] }],
    output := 20 }

theorem circ_ok : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_59069_aux

theorem PEqualNP.Outside.L_meta_59069 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877374 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_59069_aux.circ, PEqualNP.Outside.L_meta_59069_aux.circ_ok, by decide, by decide +kernel⟩
