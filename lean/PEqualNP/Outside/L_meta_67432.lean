import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67432_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C0 : Circuit :=
  { gates := [
      ⟨GateOp.or, [6, 8]⟩,
      ⟨GateOp.and, [4, 12]⟩,
      ⟨GateOp.or, [1, 13]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.and, [15, 12]⟩,
      ⟨GateOp.or, [14, 16]⟩,
      ⟨GateOp.and, [9, 15]⟩,
      ⟨GateOp.or, [17, 18]⟩,
      ⟨GateOp.or, [7, 10]⟩,
      ⟨GateOp.and, [0, 20]⟩,
      ⟨GateOp.or, [19, 21]⟩,
      ⟨GateOp.or, [3, 10]⟩,
      ⟨GateOp.or, [4, 11]⟩,
      ⟨GateOp.and, [23, 24]⟩,
      ⟨GateOp.or, [22, 25]⟩
    ]
    output := 26 }

theorem witness_ok :
    Monotone2 C0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 ∧
    C0.size ≤ 15 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14319357919 (6 * i.val + j.val)) C0 := by
  refine ⟨?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_67432_aux

theorem PEqualNP.Outside.L_meta_67432 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14319357919 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67432_aux.C0, PEqualNP.Outside.L_meta_67432_aux.witness_ok⟩
