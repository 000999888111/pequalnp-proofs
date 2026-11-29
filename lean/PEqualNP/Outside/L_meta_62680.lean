import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62680_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [0, 8]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.and, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_62680_aux

open PEqualNP.Outside.L_meta_62680_aux in
theorem PEqualNP.Outside.L_meta_62680 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673826 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
