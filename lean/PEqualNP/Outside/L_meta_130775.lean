import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

theorem PEqualNP.Outside.L_meta_130775 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4943502855 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[
      ⟨.or, [11, 0]⟩,
      ⟨.or, [7, 3]⟩,
      ⟨.or, [6, 4]⟩,
      ⟨.or, [13, 1]⟩,
      ⟨.and, [10, 1]⟩,
      ⟨.or, [13, 12]⟩,
      ⟨.or, [8, 2]⟩,
      ⟨.not, [15]⟩,
      ⟨.or, [18, 15]⟩,
      ⟨.or, [19, 9]⟩,
      ⟨.or, [21, 12]⟩,
      ⟨.and, [22, 20]⟩,
      ⟨.and, [17, 14]⟩,
      ⟨.or, [24, 16]⟩,
      ⟨.or, [25, 23]⟩
    ], 26⟩
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
