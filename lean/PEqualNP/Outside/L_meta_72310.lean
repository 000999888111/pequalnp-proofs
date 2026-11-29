import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72310_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C0 : Circuit :=
  { gates := [
      ⟨GateOp.or, [4, 9]⟩,
      ⟨GateOp.or, [3, 10]⟩,
      ⟨GateOp.not, [11]⟩,
      ⟨GateOp.or, [12, 5]⟩,
      ⟨GateOp.not, [4]⟩,
      ⟨GateOp.and, [6, 14]⟩,
      ⟨GateOp.or, [5, 15]⟩,
      ⟨GateOp.or, [13, 16]⟩,
      ⟨GateOp.and, [3, 9]⟩,
      ⟨GateOp.or, [4, 18]⟩,
      ⟨GateOp.or, [7, 9]⟩,
      ⟨GateOp.and, [19, 20]⟩,
      ⟨GateOp.or, [17, 21]⟩
    ]
    output := 22 }

theorem witness_ok :
    FanInTwo C0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 ∧
    C0.size ≤ 13 ∧
    Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658543 (5 * i.val + j.val)) C0 := by
  refine ⟨?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72310_aux

theorem PEqualNP.Outside.L_meta_72310 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658543 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_72310_aux.C0, PEqualNP.Outside.L_meta_72310_aux.witness_ok⟩
