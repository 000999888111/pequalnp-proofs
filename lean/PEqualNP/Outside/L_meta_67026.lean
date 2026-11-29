import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67026_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [2, 3] },
      { op := GateOp.or, inputs := [1, 5] },
      { op := GateOp.or, inputs := [10, 11] },
      { op := GateOp.or, inputs := [6, 7] },
      { op := GateOp.or, inputs := [15, 8] },
      { op := GateOp.or, inputs := [16, 10] },
      { op := GateOp.or, inputs := [16, 11] },
      { op := GateOp.or, inputs := [7, 8] },
      { op := GateOp.or, inputs := [19, 9] },
      { op := GateOp.or, inputs := [20, 10] },
      { op := GateOp.and, inputs := [0, 17] },
      { op := GateOp.and, inputs := [13, 14] },
      { op := GateOp.and, inputs := [12, 21] },
      { op := GateOp.and, inputs := [4, 18] },
      { op := GateOp.or, inputs := [22, 23] },
      { op := GateOp.or, inputs := [26, 24] },
      { op := GateOp.or, inputs := [27, 25] }
    ],
    output := 28 }

theorem ckt_mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ckt_back : NestedCover.ReadsBack 12 ckt := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem ckt_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52201909271 (6 * i.val + j.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_67026_aux

theorem PEqualNP.Outside.L_meta_67026 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52201909271 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67026_aux.ckt, PEqualNP.Outside.L_meta_67026_aux.ckt_mono, PEqualNP.Outside.L_meta_67026_aux.ckt_back, by decide, PEqualNP.Outside.L_meta_67026_aux.ckt_rep⟩
