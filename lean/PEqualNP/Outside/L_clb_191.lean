import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_191

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [4, 6] }, { op := GateOp.or, inputs := [5, 7] },
      { op := GateOp.or, inputs := [0, 2] }, { op := GateOp.or, inputs := [1, 3] },
      { op := GateOp.and, inputs := [0, 9] }, { op := GateOp.and, inputs := [1, 8] },
      { op := GateOp.and, inputs := [2, 5] }, { op := GateOp.and, inputs := [3, 4] },
      { op := GateOp.or, inputs := [12, 13] }, { op := GateOp.or, inputs := [14, 15] },
      { op := GateOp.or, inputs := [16, 17] },
      { op := GateOp.and, inputs := [10, 8] }, { op := GateOp.and, inputs := [11, 9] },
      { op := GateOp.and, inputs := [2, 7] }, { op := GateOp.and, inputs := [3, 6] },
      { op := GateOp.or, inputs := [19, 20] }, { op := GateOp.or, inputs := [21, 22] },
      { op := GateOp.or, inputs := [23, 24] }],
    output := 18 }

theorem upper_mono : Monotone2 upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp

theorem upper_rep : PEqualNP.Represents.Represents
    (fun u v : Fin 4 => (4698 : ℕ).testBit (4 * u.val + v.val)) upperC := by
  decide +kernel

theorem upper_rep2 : PEqualNP.Represents.Represents
    (fun u v : Fin 4 => !((4698 : ℕ).testBit (4 * u.val + v.val))) { upperC with output := 25 } := by
  decide +kernel

end PEqualNP.Outside.L_clb_191

theorem PEqualNP.Outside.L_clb_191 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 18 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4698 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4698 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  exact ⟨PEqualNP.Outside.L_clb_191.upperC, PEqualNP.Outside.L_clb_191.upper_mono, by decide,
    by decide, 25, by decide, PEqualNP.Outside.L_clb_191.upper_rep,
    PEqualNP.Outside.L_clb_191.upper_rep2⟩
