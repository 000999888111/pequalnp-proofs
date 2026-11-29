import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74818
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [
      ⟨GateOp.or, [5, 8]⟩,
      ⟨GateOp.or, [10, 9]⟩,
      ⟨GateOp.and, [4, 11]⟩,
      ⟨GateOp.or, [5, 6]⟩,
      ⟨GateOp.or, [13, 7]⟩,
      ⟨GateOp.or, [14, 9]⟩,
      ⟨GateOp.and, [3, 15]⟩,
      ⟨GateOp.or, [13, 9]⟩,
      ⟨GateOp.and, [2, 17]⟩,
      ⟨GateOp.or, [14, 8]⟩,
      ⟨GateOp.and, [1, 19]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [21, 8]⟩,
      ⟨GateOp.and, [0, 22]⟩,
      ⟨GateOp.or, [12, 16]⟩,
      ⟨GateOp.or, [24, 18]⟩,
      ⟨GateOp.or, [25, 20]⟩,
      ⟨GateOp.or, [26, 23]⟩
    ],
    output := 27 }

end PEqualNP.Outside.L_meta_74818

theorem PEqualNP.Outside.L_meta_74818 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988014 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74818.C, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74818.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
