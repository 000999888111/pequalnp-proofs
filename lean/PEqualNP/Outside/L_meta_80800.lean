import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80800_aux

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [9, 16]⟩,
    ⟨.or, [0, 4]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [10, 19]⟩, ⟨.or, [16, 1]⟩, ⟨.and, [8, 21]⟩, ⟨.or, [13, 15]⟩,
    ⟨.or, [23, 17]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_80800_aux

theorem PEqualNP.Outside.L_meta_80800 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52021485840 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80800_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80800_aux.witness]
