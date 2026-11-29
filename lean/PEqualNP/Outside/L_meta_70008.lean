import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70008_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.and, [0, 6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 16]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.and, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70008_aux

open PEqualNP.Outside.L_meta_70008_aux in
theorem PEqualNP.Outside.L_meta_70008 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672898 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
