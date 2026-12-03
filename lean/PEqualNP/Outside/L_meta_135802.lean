import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135802_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 10]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [16, 13]⟩, ⟨.or, [1, 15]⟩, ⟨.not, [18]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [20, 17]⟩, ⟨.and, [23, 19]⟩, ⟨.or, [24, 22]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135802_aux

open PEqualNP.Outside.L_meta_135802_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135802 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6525897758 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
