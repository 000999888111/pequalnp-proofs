import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72919

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [⟨GateOp.or, [5, 7]⟩,
      ⟨GateOp.or, [10, 8]⟩,
      ⟨GateOp.and, [0, 11]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [5, 6]⟩,
      ⟨GateOp.or, [14, 7]⟩,
      ⟨GateOp.or, [15, 8]⟩,
      ⟨GateOp.and, [13, 16]⟩,
      ⟨GateOp.or, [14, 9]⟩,
      ⟨GateOp.and, [3, 18]⟩,
      ⟨GateOp.or, [7, 9]⟩,
      ⟨GateOp.and, [4, 20]⟩,
      ⟨GateOp.or, [12, 17]⟩,
      ⟨GateOp.or, [22, 19]⟩,
      ⟨GateOp.or, [23, 21]⟩],
    output := 24 }

theorem mono : PEqualNP.MetaComplexity.Monotone2 circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by decide

theorem sz : circ.size ≤ 15 := by decide

set_option maxRecDepth 100000 in
theorem repr : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609965 (5 * i.val + j.val)) circ := by
  decide +kernel

end PEqualNP.Outside.L_meta_72919

theorem PEqualNP.Outside.L_meta_72919 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609965 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72919.circ,
    PEqualNP.Outside.L_meta_72919.mono,
    PEqualNP.Outside.L_meta_72919.reads,
    PEqualNP.Outside.L_meta_72919.sz,
    PEqualNP.Outside.L_meta_72919.repr⟩
