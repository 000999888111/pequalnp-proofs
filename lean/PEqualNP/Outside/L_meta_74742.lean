import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74742_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [1, 4] },
      { op := GateOp.or, inputs := [0, 3] },
      { op := GateOp.or, inputs := [6, 7] },
      { op := GateOp.or, inputs := [0, 1] },
      { op := GateOp.or, inputs := [13, 2] },
      { op := GateOp.and, inputs := [12, 10] },
      { op := GateOp.and, inputs := [8, 11] },
      { op := GateOp.and, inputs := [9, 14] },
      { op := GateOp.or, inputs := [15, 16] },
      { op := GateOp.or, inputs := [18, 17] },
      { op := GateOp.not, inputs := [19] }
    ],
    output := 20 }

theorem ckt_mono : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ckt_back : NestedCover.ReadsBack 10 ckt := by
  unfold NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_74742_aux

theorem PEqualNP.Outside.L_meta_74742 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983719 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74742_aux.ckt, PEqualNP.Outside.L_meta_74742_aux.ckt_mono, PEqualNP.Outside.L_meta_74742_aux.ckt_back, by decide, ?_⟩
  decide +kernel
