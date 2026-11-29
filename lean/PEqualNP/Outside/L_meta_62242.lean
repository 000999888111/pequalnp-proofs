import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62242

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 10]⟩,
    ⟨.or, [3, 4]⟩, ⟨.or, [2, 13]⟩,
    ⟨.and, [5, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [7, 14]⟩,
    ⟨.or, [15, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_62242

theorem PEqualNP.Outside.L_meta_62242 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7508066 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62242.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_62242.witness]
