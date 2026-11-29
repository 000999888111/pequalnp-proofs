import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70024_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [2, 8]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70024_aux

open PEqualNP.Outside.L_meta_70024_aux in
theorem PEqualNP.Outside.L_meta_70024 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673921 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
