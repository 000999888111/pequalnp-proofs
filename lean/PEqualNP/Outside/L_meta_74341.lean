import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74341_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [3, 9]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74341_aux

open PEqualNP.Outside.L_meta_74341_aux in
theorem PEqualNP.Outside.L_meta_74341 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32740449 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
