import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_135845_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [8, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [19, 10]⟩, ⟨.or, [20, 14]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [25, 9]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [28, 18]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩
theorem basis : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
end PEqualNP.Outside.L_meta_135845_aux

open PEqualNP.Outside.L_meta_135845_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135845 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12398057740 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
