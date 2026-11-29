import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67290_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [1, 9]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [12, 17]⟩,
    ⟨.or, [0, 19]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.and, [22, 25]⟩,
    ⟨.and, [23, 26]⟩,
    ⟨.and, [20, 27]⟩,
    ⟨.and, [21, 24]⟩,
    ⟨.or, [28, 30]⟩,
    ⟨.or, [29, 32]⟩,
    ⟨.or, [31, 33]⟩], 34⟩

end PEqualNP.Outside.L_meta_67290_aux

open PEqualNP.Outside.L_meta_67290_aux in
theorem PEqualNP.Outside.L_meta_67290 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58811004742 (6 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
