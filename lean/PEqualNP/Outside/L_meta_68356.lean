import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68356_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [6, 11]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [7, 19]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [13, 20]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [3, 18]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [1, 17]⟩,
    ⟨.and, [26, 26]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [21, 22]⟩,
    ⟨.and, [23, 28]⟩,
    ⟨.and, [25, 27]⟩,
    ⟨.or, [29, 31]⟩,
    ⟨.or, [24, 32]⟩,
    ⟨.or, [30, 33]⟩], 34⟩

end PEqualNP.Outside.L_meta_68356_aux

open PEqualNP.Outside.L_meta_68356_aux in
theorem PEqualNP.Outside.L_meta_68356 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48902500895 (6 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
