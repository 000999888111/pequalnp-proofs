import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72671
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [
      ⟨GateOp.or, [5, 6]⟩,
      ⟨GateOp.or, [10, 9]⟩,
      ⟨GateOp.and, [4, 11]⟩,
      ⟨GateOp.or, [6, 9]⟩,
      ⟨GateOp.and, [3, 13]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [5, 9]⟩,
      ⟨GateOp.and, [15, 16]⟩,
      ⟨GateOp.or, [10, 7]⟩,
      ⟨GateOp.or, [18, 8]⟩,
      ⟨GateOp.and, [0, 19]⟩,
      ⟨GateOp.or, [12, 14]⟩,
      ⟨GateOp.or, [21, 17]⟩,
      ⟨GateOp.or, [22, 20]⟩
    ],
    output := 23 }

end PEqualNP.Outside.L_meta_72671

theorem PEqualNP.Outside.L_meta_72671 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530735 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_72671.C, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_72671.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
