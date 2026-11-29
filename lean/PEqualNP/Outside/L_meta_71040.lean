import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71040_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [11, 18]⟩,
    ⟨.and, [14, 21]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.and, [23, 25]⟩,
    ⟨.or, [24, 26]⟩,
    ⟨.or, [22, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_71040_aux

open PEqualNP.Outside.L_meta_71040_aux in
theorem PEqualNP.Outside.L_meta_71040 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65246382630 (6 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
