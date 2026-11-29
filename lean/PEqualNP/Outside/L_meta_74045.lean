import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74045_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [0, 9]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.or, [5, 18]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [17, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74045_aux

open PEqualNP.Outside.L_meta_74045_aux in
theorem PEqualNP.Outside.L_meta_74045 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922543 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
