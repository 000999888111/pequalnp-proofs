import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73235

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 9]⟩, ⟨.not, [8]⟩,
  ⟨.and, [0, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 14]⟩,
  ⟨.and, [4, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [17]⟩, ⟨.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_73235

theorem PEqualNP.Outside.L_meta_73235 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620391 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73235.C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_73235.C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
