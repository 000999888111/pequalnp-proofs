import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130765_aux
def circ : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 8]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [5, 15]⟩, ⟨.not, [17]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [12, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [14, 19]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [22, 24]⟩, ⟨.or, [21, 25]⟩], 26⟩
theorem circ_fit : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_130765_aux

open PEqualNP.Outside.L_meta_130765_aux in
theorem PEqualNP.Outside.L_meta_130765 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4255413576 (6 * i.val + j.val)) C) := by
  refine ⟨circ, circ_fit, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
