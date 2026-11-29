import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74165
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [3, 8]⟩,
      ⟨GateOp.or, [2, 11]⟩,
      ⟨GateOp.or, [4, 10]⟩,
      ⟨GateOp.or, [0, 13]⟩,
      ⟨GateOp.or, [1, 9]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.and, [11, 14]⟩,
      ⟨GateOp.and, [15, 16]⟩,
      ⟨GateOp.or, [17, 18]⟩,
      ⟨GateOp.or, [19, 5]⟩
    ],
    output := 20 }

end PEqualNP.Outside.L_meta_74165

theorem PEqualNP.Outside.L_meta_74165 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985961 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74165.C, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74165.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
