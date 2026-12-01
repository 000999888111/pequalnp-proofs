import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116032

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_116032

theorem PEqualNP.Outside.L_meta_116032 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235751 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [13]⟩], 14⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
