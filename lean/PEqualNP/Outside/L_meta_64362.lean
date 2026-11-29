import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64362

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [⟨GateOp.or, [5, 9]⟩,
      ⟨GateOp.and, [4, 10]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [5, 8]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [7, 12]⟩,
      ⟨GateOp.and, [3, 13]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.and, [15, 17]⟩,
      ⟨GateOp.or, [0, 14]⟩,
      ⟨GateOp.or, [11, 18]⟩,
      ⟨GateOp.and, [6, 19]⟩,
      ⟨GateOp.or, [16, 20]⟩,
      ⟨GateOp.or, [21, 22]⟩],
    output := 23 }

theorem mono : PEqualNP.MetaComplexity.Monotone2 circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by decide

theorem sz : circ.size ≤ 14 := by decide

set_option maxRecDepth 100000 in
theorem repr : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193570 (5 * i.val + j.val)) circ := by
  decide +kernel

end PEqualNP.Outside.L_meta_64362

theorem PEqualNP.Outside.L_meta_64362 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193570 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_64362.circ,
    PEqualNP.Outside.L_meta_64362.mono,
    PEqualNP.Outside.L_meta_64362.reads,
    PEqualNP.Outside.L_meta_64362.sz,
    PEqualNP.Outside.L_meta_64362.repr⟩
