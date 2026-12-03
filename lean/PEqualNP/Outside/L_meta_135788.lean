import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135788_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [11, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [17, 9]⟩, ⟨.or, [3, 18]⟩, ⟨.and, [19, 16]⟩, ⟨.and, [18, 13]⟩, ⟨.or, [20, 15]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [13, 22]⟩, ⟨.or, [23, 21]⟩, ⟨.not, [24]⟩, ⟨.or, [26, 25]⟩], 27⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135788_aux

open PEqualNP.Outside.L_meta_135788_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135788 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7392768835 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
