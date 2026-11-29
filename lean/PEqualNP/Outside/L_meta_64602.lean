import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64602 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295111 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [12, 13]⟩,
    ⟨.or, [13, 7]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [17, 7]⟩, ⟨.and, [0, 18]⟩,
    ⟨.or, [11, 14]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide
  · decide
  · decide
