import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75150

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.and, [3, 9]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [12, 17]⟩,
    ⟨.or, [10, 18]⟩,
    ⟨.or, [5, 19]⟩,
    ⟨.or, [4, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75150

open PEqualNP.Outside.L_meta_75150 in
theorem PEqualNP.Outside.L_meta_75150 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33076583 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
