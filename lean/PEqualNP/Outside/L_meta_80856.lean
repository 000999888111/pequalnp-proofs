import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80856_aux

def witness : Circuit :=
  ⟨[⟨.or, [6, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [3, 16]⟩,
    ⟨.or, [16, 7]⟩, ⟨.and, [0, 18]⟩, ⟨.or, [14, 6]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [5, 21]⟩, ⟨.or, [18, 14]⟩,
    ⟨.and, [4, 23]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [25, 17]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80856_aux

theorem PEqualNP.Outside.L_meta_80856 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57954945114 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80856_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80856_aux.witness]
