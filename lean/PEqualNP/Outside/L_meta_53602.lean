import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53602_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def A : Fin 4 → Fin 6 → Bool := fun (u : Fin 4) (v : Fin 6) => (1036158 : ℕ).testBit (6 * u.val + v.val)

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [6, 7] }, { op := GateOp.or, inputs := [10, 8] },
      { op := GateOp.or, inputs := [11, 9] }, { op := GateOp.or, inputs := [12, 3] },
      { op := GateOp.or, inputs := [0, 4] }, { op := GateOp.or, inputs := [1, 5] },
      { op := GateOp.and, inputs := [14, 15] }, { op := GateOp.or, inputs := [13, 16] },
      { op := GateOp.or, inputs := [14, 15] }, { op := GateOp.or, inputs := [18, 2] },
      { op := GateOp.and, inputs := [17, 19] }],
    output := 20 }

theorem upper_mono : Monotone2 upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upper_rep : PEqualNP.Represents.Represents A upperC := by
  decide +kernel

end PEqualNP.Outside.L_meta_53602_aux

theorem PEqualNP.Outside.L_meta_53602 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1036158 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  exact ⟨PEqualNP.Outside.L_meta_53602_aux.upperC, PEqualNP.Outside.L_meta_53602_aux.upper_mono, by decide, PEqualNP.Outside.L_meta_53602_aux.upper_rep⟩
