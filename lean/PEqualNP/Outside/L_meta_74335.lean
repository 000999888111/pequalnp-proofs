import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74335
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [
      ⟨GateOp.or, [5, 6]⟩,
      ⟨GateOp.or, [10, 7]⟩,
      ⟨GateOp.and, [3, 11]⟩,
      ⟨GateOp.and, [2, 10]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.and, [14, 5]⟩,
      ⟨GateOp.or, [4, 12]⟩,
      ⟨GateOp.or, [16, 13]⟩,
      ⟨GateOp.or, [17, 15]⟩
    ],
    output := 18 }

end PEqualNP.Outside.L_meta_74335

theorem PEqualNP.Outside.L_meta_74335 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32738337 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74335.C, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74335.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
