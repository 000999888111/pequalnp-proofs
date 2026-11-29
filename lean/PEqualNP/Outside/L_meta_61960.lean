import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61960

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.not, [4]⟩,
      ⟨GateOp.and, [5, 12]⟩,
      ⟨GateOp.and, [7, 11]⟩,
      ⟨GateOp.or, [4, 10]⟩,
      ⟨GateOp.and, [6, 15]⟩,
      ⟨GateOp.or, [13, 14]⟩,
      ⟨GateOp.or, [16, 17]⟩],
    output := 18 }

theorem fanin : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by decide

theorem sz : circ.size ≤ 9 := by decide

set_option maxRecDepth 100000 in
theorem repr : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6460515 (5 * i.val + j.val)) circ := by
  decide +kernel

end PEqualNP.Outside.L_meta_61960

theorem PEqualNP.Outside.L_meta_61960 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6460515 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_61960.circ,
    PEqualNP.Outside.L_meta_61960.fanin,
    PEqualNP.Outside.L_meta_61960.reads,
    PEqualNP.Outside.L_meta_61960.sz,
    PEqualNP.Outside.L_meta_61960.repr⟩
