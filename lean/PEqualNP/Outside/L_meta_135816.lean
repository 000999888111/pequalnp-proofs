import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135816_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 8]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [16, 15]⟩, ⟨.and, [19, 17]⟩, ⟨.not, [20]⟩, ⟨.and, [23, 18]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135816_aux

open PEqualNP.Outside.L_meta_135816_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135816 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18037008739 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
