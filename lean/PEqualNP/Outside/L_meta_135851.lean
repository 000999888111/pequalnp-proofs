import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135851_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 11]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [15, 2]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [20, 18]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [17, 21]⟩, ⟨.not, [22]⟩, ⟨.and, [23, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135851_aux

open PEqualNP.Outside.L_meta_135851_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135851 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
