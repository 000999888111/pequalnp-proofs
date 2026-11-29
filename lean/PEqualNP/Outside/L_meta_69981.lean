import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69981

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [⟨GateOp.not, [0]⟩,
      ⟨GateOp.and, [5, 10]⟩,
      ⟨GateOp.not, [4]⟩,
      ⟨GateOp.and, [3, 7]⟩,
      ⟨GateOp.or, [6, 13]⟩,
      ⟨GateOp.and, [12, 14]⟩,
      ⟨GateOp.and, [4, 8]⟩,
      ⟨GateOp.or, [15, 16]⟩,
      ⟨GateOp.or, [11, 17]⟩],
    output := 18 }

theorem fanin : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by decide

theorem sz : circ.size ≤ 11 := by decide

set_option maxRecDepth 100000 in
theorem repr : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669730 (5 * i.val + j.val)) circ := by
  decide +kernel

end PEqualNP.Outside.L_meta_69981

theorem PEqualNP.Outside.L_meta_69981 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669730 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_69981.circ,
    PEqualNP.Outside.L_meta_69981.fanin,
    PEqualNP.Outside.L_meta_69981.reads,
    PEqualNP.Outside.L_meta_69981.sz,
    PEqualNP.Outside.L_meta_69981.repr⟩
