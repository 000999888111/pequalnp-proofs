import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_133915

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [13, 18]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [6, 19]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [1, 22]⟩, ⟨.not, [24]⟩, ⟨.and, [23, 25]⟩], 26⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_133915

theorem PEqualNP.Outside.L_meta_133915 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4006711319 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_133915.witness, PEqualNP.Outside.L_meta_133915.basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
