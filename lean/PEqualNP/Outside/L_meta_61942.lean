import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61942 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5409891 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := {
    gates := [⟨.or, [3, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 11]⟩,
      ⟨.and, [7, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [5, 14]⟩]
    output := 15 }
  refine ⟨C, ?_, by decide, by decide, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.Represents.Represents
    decide +kernel
