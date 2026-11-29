import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63888

open PEqualNP.CircuitLowerBounds

-- Four rectangles: rows 0-2 with columns 0-1, and the remaining parts of rows 2, 3 and 4.
def C : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [11, 12]⟩,
    ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 9]⟩,
    ⟨.or, [13, 14]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_63888

theorem PEqualNP.Outside.L_meta_63888 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079395 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63888.C,
    by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_63888.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide,
    by decide, by decide +kernel⟩
