import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80664_aux

def witness : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [4, 16]⟩,
    ⟨.or, [7, 9]⟩, ⟨.or, [18, 10]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [19, 16]⟩, ⟨.and, [5, 22]⟩,
    ⟨.or, [3, 12]⟩, ⟨.or, [24, 15]⟩, ⟨.or, [25, 17]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_80664_aux

theorem PEqualNP.Outside.L_meta_80664 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33420190529 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80664_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80664_aux.witness]
