import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69761

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [⟨GateOp.not, [0]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.and, [4, 11]⟩,
      ⟨GateOp.and, [5, 10]⟩,
      ⟨GateOp.or, [12, 13]⟩],
    output := 14 }

theorem fanin : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by decide

theorem sz : circ.size ≤ 6 := by decide

set_option maxRecDepth 100000 in
theorem repr : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7373856 (5 * i.val + j.val)) circ := by
  decide +kernel

end PEqualNP.Outside.L_meta_69761

theorem PEqualNP.Outside.L_meta_69761 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7373856 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_69761.circ,
    PEqualNP.Outside.L_meta_69761.fanin,
    PEqualNP.Outside.L_meta_69761.reads,
    PEqualNP.Outside.L_meta_69761.sz,
    PEqualNP.Outside.L_meta_69761.repr⟩
