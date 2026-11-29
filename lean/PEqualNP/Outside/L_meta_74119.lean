import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74119_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [6, 9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [5, 16]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [14, 17]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [18, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74119_aux

open PEqualNP.Outside.L_meta_74119_aux in
theorem PEqualNP.Outside.L_meta_74119 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983777 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
