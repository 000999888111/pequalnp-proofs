import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_135821_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [8, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [18, 16]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [20, 19]⟩, ⟨.not, [21]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [17, 22]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [25, 24]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135821_aux

open PEqualNP.Outside.L_meta_135821_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135821 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15323271515 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
