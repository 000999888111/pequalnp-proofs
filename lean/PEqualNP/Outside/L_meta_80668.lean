import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80668_aux

def witness : Circuit :=
  ⟨[⟨.or, [7, 10]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [14, 7]⟩,
    ⟨.and, [4, 17]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [0, 19]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [21, 8]⟩, ⟨.or, [22, 11]⟩,
    ⟨.and, [5, 23]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [25, 16]⟩, ⟨.or, [26, 18]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80668_aux

theorem PEqualNP.Outside.L_meta_80668 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59302474940 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80668_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80668_aux.witness]
