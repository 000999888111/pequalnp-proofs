import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69963_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_69963_aux

open PEqualNP.Outside.L_meta_69963_aux in
theorem PEqualNP.Outside.L_meta_69963 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640129 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
