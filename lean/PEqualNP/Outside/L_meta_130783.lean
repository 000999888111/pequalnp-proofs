import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130783_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [7, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [1, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [22, 19]⟩, ⟨.not, [21]⟩, ⟨.and, [24, 23]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_130783_aux

open PEqualNP.Outside.L_meta_130783_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_130783 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5288731340 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
