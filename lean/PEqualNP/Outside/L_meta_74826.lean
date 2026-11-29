import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74826
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [
      ⟨GateOp.or, [5, 8]⟩,
      ⟨GateOp.or, [10, 9]⟩,
      ⟨GateOp.and, [4, 11]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [8, 9]⟩,
      ⟨GateOp.and, [13, 14]⟩,
      ⟨GateOp.or, [5, 6]⟩,
      ⟨GateOp.or, [16, 7]⟩,
      ⟨GateOp.or, [17, 9]⟩,
      ⟨GateOp.and, [1, 18]⟩,
      ⟨GateOp.or, [17, 8]⟩,
      ⟨GateOp.and, [0, 20]⟩,
      ⟨GateOp.or, [12, 15]⟩,
      ⟨GateOp.or, [22, 19]⟩,
      ⟨GateOp.or, [23, 21]⟩
    ],
    output := 24 }

end PEqualNP.Outside.L_meta_74826

theorem PEqualNP.Outside.L_meta_74826 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27026159 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74826.C, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74826.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
