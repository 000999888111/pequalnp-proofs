import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62998_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [0, 3] },
      { op := GateOp.or, inputs := [10, 4] },
      { op := GateOp.or, inputs := [2, 3] },
      { op := GateOp.or, inputs := [12, 4] },
      { op := GateOp.or, inputs := [12, 1] },
      { op := GateOp.and, inputs := [5, 13] },
      { op := GateOp.and, inputs := [6, 11] },
      { op := GateOp.and, inputs := [7, 14] },
      { op := GateOp.and, inputs := [8, 4] },
      { op := GateOp.or, inputs := [15, 16] },
      { op := GateOp.or, inputs := [19, 17] },
      { op := GateOp.or, inputs := [20, 18] }
    ],
    output := 21 }

theorem ckt_mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ckt_back : NestedCover.ReadsBack 10 ckt := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem ckt_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768962 (5 * i.val + j.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_62998_aux

theorem PEqualNP.Outside.L_meta_62998 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768962 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62998_aux.ckt, PEqualNP.Outside.L_meta_62998_aux.ckt_mono, PEqualNP.Outside.L_meta_62998_aux.ckt_back, by decide, PEqualNP.Outside.L_meta_62998_aux.ckt_rep⟩
