import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70440_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.and, [2, 6]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.or, [5, 16]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.not, [18]⟩,
    ⟨.and, [19, 21]⟩,
    ⟨.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_70440_aux

open PEqualNP.Outside.L_meta_70440_aux in
theorem PEqualNP.Outside.L_meta_70440 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030851 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
