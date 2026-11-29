import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75156 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33078503 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [16, 13]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [18, 15]⟩], 19⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
