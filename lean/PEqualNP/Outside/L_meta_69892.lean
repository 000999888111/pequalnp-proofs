import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_69892 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8625376 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [0, 9]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [11, 14]⟩], 15⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide
  · decide
  · decide
