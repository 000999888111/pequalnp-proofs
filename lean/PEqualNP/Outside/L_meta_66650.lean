import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_66650

private def sharedPrefixCircuit : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 9]⟩,
    ⟨.or, [12, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [7, 11]⟩,
    ⟨.or, [1, 5]⟩, ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 17]⟩, ⟨.and, [18, 14]⟩,
    ⟨.and, [2, 15]⟩, ⟨.and, [19, 16]⟩,
    ⟨.or, [20, 21]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_66650

theorem PEqualNP.Outside.L_meta_66650 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16498078690 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_66650.sharedPrefixCircuit, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.Outside.L_meta_66650.sharedPrefixCircuit, PEqualNP.MetaComplexity.Monotone2]
