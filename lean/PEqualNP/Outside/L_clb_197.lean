import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_197

open PEqualNP.CircuitLowerBounds

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [2, 3] }, { op := GateOp.or, inputs := [6, 7] }, { op := GateOp.or, inputs := [1, 3] }, { op := GateOp.or, inputs := [5, 7] }, { op := GateOp.or, inputs := [0, 2] }, { op := GateOp.and, inputs := [8, 9] }, { op := GateOp.and, inputs := [10, 11] }, { op := GateOp.and, inputs := [12, 4] }, { op := GateOp.or, inputs := [13, 14] }, { op := GateOp.or, inputs := [16, 15] }, { op := GateOp.or, inputs := [11, 6] }, { op := GateOp.and, inputs := [0, 18] }, { op := GateOp.and, inputs := [10, 4] }, { op := GateOp.and, inputs := [1, 6] }, { op := GateOp.and, inputs := [2, 5] }, { op := GateOp.or, inputs := [19, 20] }, { op := GateOp.or, inputs := [21, 22] }, { op := GateOp.or, inputs := [23, 24] }],
    output := 25 }

theorem upper_mono : PEqualNP.MetaComplexity.Monotone2 upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep1 : PEqualNP.Represents.Represents (fun u v : Fin 4 => (4702 : ℕ).testBit (4 * u.val + v.val)) upperC := by
  decide +kernel

theorem rep2 : PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4702 : ℕ).testBit (4 * u.val + v.val))) { upperC with output := 17 } := by
  decide +kernel

end PEqualNP.Outside.L_clb_197

theorem PEqualNP.Outside.L_clb_197 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 18 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4702 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4702 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_197.upperC, PEqualNP.Outside.L_clb_197.upper_mono, by decide, by decide,
    17, by decide, PEqualNP.Outside.L_clb_197.rep1, PEqualNP.Outside.L_clb_197.rep2⟩
