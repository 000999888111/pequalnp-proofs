import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_124664_aux

def witness : Circuit :=
  ⟨[⟨.or, [4, 8]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [12, 11]⟩,
    ⟨.or, [3, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 12]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_124664_aux

theorem PEqualNP.Outside.L_meta_124664 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21606759 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_124664_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_124664_aux.witness]
