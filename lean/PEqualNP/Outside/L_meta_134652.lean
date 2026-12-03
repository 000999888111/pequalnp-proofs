import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134652_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [10, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [12, 2]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [18, 11]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [23, 22]⟩, ⟨.or, [21, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_134652_aux

open PEqualNP.Outside.L_meta_134652_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134652 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9938394685 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
