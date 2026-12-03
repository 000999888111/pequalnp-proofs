import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135814_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [10, 3]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [18, 16]⟩, ⟨.or, [20, 19]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [22, 21]⟩, ⟨.not, [24]⟩, ⟨.or, [25, 23]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135814_aux

open PEqualNP.Outside.L_meta_135814_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135814 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17753865830 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
