import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_124666_aux

def witness : Circuit :=
  ⟨[⟨.or, [2, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [0, 14]⟩,
    ⟨.and, [15, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [17, 6]⟩, ⟨.or, [18, 19]⟩,
    ⟨.or, [21, 16]⟩, ⟨.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_124666_aux

theorem PEqualNP.Outside.L_meta_124666 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607750 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_124666_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_124666_aux.witness]
