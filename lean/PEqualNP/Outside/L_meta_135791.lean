import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135791_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [11, 6]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [16, 3]⟩, ⟨.or, [17, 0]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [18, 19]⟩, ⟨.not, [20]⟩, ⟨.or, [17, 15]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [24, 14]⟩, ⟨.or, [25, 23]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135791_aux

open PEqualNP.Outside.L_meta_135791_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135791 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12529996754 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
