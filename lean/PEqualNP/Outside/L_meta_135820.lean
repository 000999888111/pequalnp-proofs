import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135820_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [11, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [17, 10]⟩, ⟨.or, [19, 20]⟩, ⟨.not, [21]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135820_aux

open PEqualNP.Outside.L_meta_135820_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135820 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11496367374 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
