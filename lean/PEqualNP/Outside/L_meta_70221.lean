import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70221_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [3, 6]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [15, 19]⟩,
    ⟨.or, [14, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_70221_aux

open PEqualNP.Outside.L_meta_70221_aux in
theorem PEqualNP.Outside.L_meta_70221 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803813 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
