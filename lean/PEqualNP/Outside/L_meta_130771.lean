import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130771_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [7, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [18, 17]⟩, ⟨.and, [18, 12]⟩, ⟨.or, [15, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [14, 12]⟩, ⟨.not, [23]⟩, ⟨.and, [16, 24]⟩, ⟨.or, [25, 22]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_130771_aux

open PEqualNP.Outside.L_meta_130771_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_130771 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4801809954 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
