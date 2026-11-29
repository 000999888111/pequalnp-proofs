import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81164_aux

def witness : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [3, 16]⟩,
    ⟨.or, [14, 9]⟩, ⟨.and, [4, 18]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [5, 21]⟩, ⟨.or, [14, 7]⟩,
    ⟨.or, [23, 11]⟩, ⟨.and, [2, 24]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [26, 17]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 22]⟩,
    ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_81164_aux

theorem PEqualNP.Outside.L_meta_81164 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56256050245 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81164_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_81164_aux.witness]
