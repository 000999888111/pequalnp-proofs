import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_135881_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 9]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [17, 15]⟩, ⟨.not, [19]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [22, 24]⟩, ⟨.or, [21, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135881_aux

open PEqualNP.Outside.L_meta_135881_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135881 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9123161446 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
