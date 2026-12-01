import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120144 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444934 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
