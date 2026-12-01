import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_124646_aux

def witness : Circuit :=
  ⟨[⟨.or, [0, 8]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [10, 11]⟩,
    ⟨.and, [11, 10]⟩, ⟨.not, [15]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [16, 19]⟩, ⟨.and, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_124646_aux

theorem PEqualNP.Outside.L_meta_124646 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559174 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_124646_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_124646_aux.witness]
