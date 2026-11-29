import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69894_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.not, [4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_69894_aux

open PEqualNP.Outside.L_meta_69894_aux in
theorem PEqualNP.Outside.L_meta_69894 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8625379 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
