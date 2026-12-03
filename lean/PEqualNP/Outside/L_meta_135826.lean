import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135826_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [9]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [21, 10]⟩, ⟨.and, [4, 22]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [25, 18]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135826_aux

open PEqualNP.Outside.L_meta_135826_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135826 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2502750519 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
