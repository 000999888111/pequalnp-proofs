import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135815_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [11, 9]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [17, 14]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [15, 1]⟩, ⟨.or, [20, 19]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [5, 18]⟩, ⟨.and, [23, 21]⟩, ⟨.not, [24]⟩, ⟨.and, [25, 22]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135815_aux

open PEqualNP.Outside.L_meta_135815_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135815 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2533013106 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
