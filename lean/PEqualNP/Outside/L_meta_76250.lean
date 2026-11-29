import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76250

def candidate : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [2, 16]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [7, 18]⟩,
    ⟨.and, [8, 21]⟩,
    ⟨.and, [9, 17]⟩,
    ⟨.and, [10, 19]⟩,
    ⟨.and, [11, 20]⟩,
    ⟨.or, [23, 24]⟩,
    ⟨.or, [22, 25]⟩,
    ⟨.or, [26, 28]⟩,
    ⟨.or, [27, 30]⟩,
    ⟨.or, [29, 31]⟩], 32⟩

end PEqualNP.Outside.L_meta_76250

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem PEqualNP.Outside.L_meta_76250 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15509449339 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_76250.candidate, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_76250.candidate]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
