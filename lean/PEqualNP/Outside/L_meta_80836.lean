import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80836_aux

def witness : Circuit :=
  ⟨[⟨.and, [11, 0]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [15, 1]⟩,
    ⟨.or, [17, 2]⟩, ⟨.and, [9, 18]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [20, 3]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [8, 22]⟩,
    ⟨.or, [12, 14]⟩, ⟨.or, [24, 16]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_80836_aux

theorem PEqualNP.Outside.L_meta_80836 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30468522918 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80836_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80836_aux.witness]
