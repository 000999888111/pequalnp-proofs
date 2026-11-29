import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69911_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_69911_aux

open PEqualNP.Outside.L_meta_69911_aux in
theorem PEqualNP.Outside.L_meta_69911 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8658145 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
