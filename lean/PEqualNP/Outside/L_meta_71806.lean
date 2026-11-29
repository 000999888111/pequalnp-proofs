import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71806_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.and, [0, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.and, [11, 20]⟩,
    ⟨.or, [10, 17]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [21, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_71806_aux

open PEqualNP.Outside.L_meta_71806_aux in
theorem PEqualNP.Outside.L_meta_71806 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495821 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
