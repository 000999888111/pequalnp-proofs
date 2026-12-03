import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135801_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [15]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [19, 16]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [20, 14]⟩, ⟨.or, [22, 18]⟩, ⟨.and, [1, 21]⟩, ⟨.or, [23, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135801_aux

open PEqualNP.Outside.L_meta_135801_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135801 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5321848578 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
