import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71936_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.and, [1, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.not, [20]⟩,
    ⟨.or, [19, 21]⟩,
    ⟨.and, [15, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_71936_aux

open PEqualNP.Outside.L_meta_71936_aux in
theorem PEqualNP.Outside.L_meta_71936 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561314 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
