import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66648_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.and, [0, 10]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [14, 18]⟩,
    ⟨.or, [0, 16]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [15, 19]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 23]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [19, 24]⟩,
    ⟨.or, [8, 21]⟩,
    ⟨.and, [20, 27]⟩,
    ⟨.or, [11, 25]⟩,
    ⟨.and, [26, 29]⟩,
    ⟨.or, [22, 28]⟩,
    ⟨.or, [2, 17]⟩,
    ⟨.and, [30, 32]⟩,
    ⟨.or, [31, 33]⟩], 34⟩

end PEqualNP.Outside.L_meta_66648_aux

open PEqualNP.Outside.L_meta_66648_aux in
theorem PEqualNP.Outside.L_meta_66648 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38488973911 (6 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
