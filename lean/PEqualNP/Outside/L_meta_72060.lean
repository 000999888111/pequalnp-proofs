import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72060_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [7, 8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.and, [3, 17]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_72060_aux

open PEqualNP.Outside.L_meta_72060_aux in
theorem PEqualNP.Outside.L_meta_72060 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609637 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
