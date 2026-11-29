import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65420_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [5, 6]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.and, [15, 18]⟩,
    ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_65420_aux

open PEqualNP.Outside.L_meta_65420_aux in
theorem PEqualNP.Outside.L_meta_65420 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20327652 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
