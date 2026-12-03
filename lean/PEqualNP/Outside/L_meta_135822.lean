import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_135822_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [7, 2]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [6, 16]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [13, 19]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [13, 21]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [18, 22]⟩, ⟨.not, [24]⟩, ⟨.and, [23, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135822_aux

open PEqualNP.Outside.L_meta_135822_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135822 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18999108171 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
