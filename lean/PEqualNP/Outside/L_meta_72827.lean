import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72827_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [13, 18]⟩,
    ⟨.and, [11, 17]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [19, 21]⟩,
    ⟨.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_72827_aux

open PEqualNP.Outside.L_meta_72827_aux in
theorem PEqualNP.Outside.L_meta_72827 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21579279 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
