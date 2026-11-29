import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72340

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [⟨GateOp.and, [0, 7]⟩,
      ⟨GateOp.and, [3, 5]⟩,
      ⟨GateOp.or, [6, 8]⟩,
      ⟨GateOp.or, [0, 11]⟩,
      ⟨GateOp.or, [6, 10]⟩,
      ⟨GateOp.or, [4, 10]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.or, [13, 14]⟩,
      ⟨GateOp.or, [1, 16]⟩,
      ⟨GateOp.not, [18]⟩,
      ⟨GateOp.or, [1, 15]⟩,
      ⟨GateOp.and, [9, 18]⟩,
      ⟨GateOp.or, [9, 15]⟩,
      ⟨GateOp.or, [17, 20]⟩,
      ⟨GateOp.and, [19, 22]⟩,
      ⟨GateOp.not, [22]⟩,
      ⟨GateOp.and, [23, 25]⟩,
      ⟨GateOp.or, [24, 26]⟩],
    output := 27 }

theorem fanin : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by decide

theorem sz : circ.size ≤ 18 := by decide

set_option maxRecDepth 100000 in
theorem repr : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661611 (5 * i.val + j.val)) circ := by
  decide +kernel

end PEqualNP.Outside.L_meta_72340

theorem PEqualNP.Outside.L_meta_72340 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661611 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72340.circ,
    PEqualNP.Outside.L_meta_72340.fanin,
    PEqualNP.Outside.L_meta_72340.reads,
    PEqualNP.Outside.L_meta_72340.sz,
    PEqualNP.Outside.L_meta_72340.repr⟩
