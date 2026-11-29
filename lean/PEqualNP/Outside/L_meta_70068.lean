import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70068_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [0, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70068_aux

open PEqualNP.Outside.L_meta_70068_aux in
theorem PEqualNP.Outside.L_meta_70068 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739296 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
