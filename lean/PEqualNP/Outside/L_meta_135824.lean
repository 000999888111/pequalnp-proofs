import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135824_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [11, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [15, 2]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [14, 9]⟩, ⟨.not, [16]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [19, 13]⟩, ⟨.and, [18, 20]⟩, ⟨.and, [22, 21]⟩, ⟨.or, [23, 25]⟩, ⟨.or, [26, 24]⟩], 27⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135824_aux

open PEqualNP.Outside.L_meta_135824_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135824 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5760582255 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
