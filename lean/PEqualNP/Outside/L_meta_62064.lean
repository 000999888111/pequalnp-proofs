import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62064_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [2, 3] },
      { op := GateOp.or, inputs := [0, 5] },
      { op := GateOp.or, inputs := [12, 13] },
      { op := GateOp.or, inputs := [14, 1] },
      { op := GateOp.or, inputs := [1, 3] },
      { op := GateOp.or, inputs := [0, 4] },
      { op := GateOp.or, inputs := [16, 17] },
      { op := GateOp.or, inputs := [7, 11] },
      { op := GateOp.and, inputs := [6, 12] },
      { op := GateOp.and, inputs := [19, 14] },
      { op := GateOp.and, inputs := [10, 15] },
      { op := GateOp.and, inputs := [8, 16] },
      { op := GateOp.and, inputs := [9, 18] },
      { op := GateOp.or, inputs := [20, 21] },
      { op := GateOp.or, inputs := [25, 22] },
      { op := GateOp.or, inputs := [26, 23] },
      { op := GateOp.or, inputs := [27, 24] }],
    output := 28 }

theorem ckt_mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ckt_back : NestedCover.ReadsBack 12 ckt := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem ckt_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53838034746 (6 * i.val + j.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_62064_aux

theorem PEqualNP.Outside.L_meta_62064 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53838034746 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62064_aux.ckt, PEqualNP.Outside.L_meta_62064_aux.ckt_mono, PEqualNP.Outside.L_meta_62064_aux.ckt_back, by decide, PEqualNP.Outside.L_meta_62064_aux.ckt_rep⟩
