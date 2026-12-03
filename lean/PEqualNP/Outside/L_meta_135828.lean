import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135828_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [6, 5]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [17, 16]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 10]⟩, ⟨.not, [21]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [23, 19]⟩, ⟨.or, [22, 24]⟩], 25⟩

theorem legal : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_135828_aux

theorem PEqualNP.Outside.L_meta_135828 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14514288807 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_135828_aux.witness, PEqualNP.Outside.L_meta_135828_aux.legal, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide +kernel
