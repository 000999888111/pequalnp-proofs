import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133952_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [2, 5] },
      { op := GateOp.or, inputs := [1, 6] },
      { op := GateOp.and, inputs := [0, 7] },
      { op := GateOp.or, inputs := [3, 8] },
      { op := GateOp.not, inputs := [9] },
      { op := GateOp.or, inputs := [9, 11] },
      { op := GateOp.or, inputs := [10, 12] },
      { op := GateOp.or, inputs := [4, 13] },
      { op := GateOp.and, inputs := [14, 16] },
      { op := GateOp.and, inputs := [15, 17] },
      { op := GateOp.or, inputs := [18, 19] }
    ],
    output := 20 }

theorem ckt_mono : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ckt_back : NestedCover.ReadsBack 10 ckt := by
  unfold NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_133952_aux

theorem PEqualNP.Outside.L_meta_133952 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561189 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_133952_aux.ckt, PEqualNP.Outside.L_meta_133952_aux.ckt_mono, PEqualNP.Outside.L_meta_133952_aux.ckt_back, by decide, ?_⟩
  decide +kernel
