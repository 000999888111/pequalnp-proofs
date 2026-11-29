import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64468_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [1, 2] },
      { op := GateOp.or, inputs := [9, 10] },
      { op := GateOp.or, inputs := [0, 11] },
      { op := GateOp.or, inputs := [2, 7] },
      { op := GateOp.or, inputs := [3, 5] },
      { op := GateOp.or, inputs := [4, 6] },
      { op := GateOp.or, inputs := [8, 13] },
      { op := GateOp.and, inputs := [14, 16] },
      { op := GateOp.or, inputs := [12, 14] },
      { op := GateOp.and, inputs := [15, 18] },
      { op := GateOp.or, inputs := [17, 19] }
    ],
    output := 20 }

theorem ckt_mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ckt_back : NestedCover.ReadsBack 10 ckt := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem ckt_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18287682 (5 * i.val + j.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_64468_aux

theorem PEqualNP.Outside.L_meta_64468 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18287682 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64468_aux.ckt, PEqualNP.Outside.L_meta_64468_aux.ckt_mono, PEqualNP.Outside.L_meta_64468_aux.ckt_back, by decide, PEqualNP.Outside.L_meta_64468_aux.ckt_rep⟩
