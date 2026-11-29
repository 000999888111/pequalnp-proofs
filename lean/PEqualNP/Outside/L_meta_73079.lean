import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73079_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [3, 4] },
      { op := GateOp.or, inputs := [1, 2] },
      { op := GateOp.or, inputs := [10, 2] },
      { op := GateOp.or, inputs := [11, 4] },
      { op := GateOp.or, inputs := [11, 0] },
      { op := GateOp.or, inputs := [14, 3] },
      { op := GateOp.and, inputs := [5, 12] },
      { op := GateOp.and, inputs := [6, 15] },
      { op := GateOp.and, inputs := [7, 13] },
      { op := GateOp.and, inputs := [8, 11] },
      { op := GateOp.and, inputs := [9, 10] },
      { op := GateOp.or, inputs := [16, 17] },
      { op := GateOp.or, inputs := [21, 18] },
      { op := GateOp.or, inputs := [22, 19] },
      { op := GateOp.or, inputs := [23, 20] }
    ],
    output := 24 }

theorem ckt_mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ckt_back : NestedCover.ReadsBack 10 ckt := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem ckt_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658498 (5 * i.val + j.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_73079_aux

theorem PEqualNP.Outside.L_meta_73079 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658498 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_73079_aux.ckt, PEqualNP.Outside.L_meta_73079_aux.ckt_mono, PEqualNP.Outside.L_meta_73079_aux.ckt_back, by decide, PEqualNP.Outside.L_meta_73079_aux.ckt_rep⟩
