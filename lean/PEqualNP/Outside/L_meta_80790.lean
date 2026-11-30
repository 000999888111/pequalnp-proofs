import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80790_aux

def witness : Circuit :=
  ⟨[⟨.or, [3, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [15, 9]⟩,
    ⟨.or, [14, 4]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [17, 12]⟩, ⟨.and, [7, 16]⟩, ⟨.or, [20, 8]⟩,
    ⟨.and, [19, 18]⟩, ⟨.or, [22, 24]⟩, ⟨.and, [23, 21]⟩, ⟨.or, [26, 25]⟩], 27⟩

end PEqualNP.Outside.L_meta_80790_aux

theorem PEqualNP.Outside.L_meta_80790 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27362750466 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80790_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80790_aux.witness]
