import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135855

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [8, 22]⟩, ⟨.not, [21]⟩, ⟨.and, [23, 24]⟩], 25⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135855

theorem PEqualNP.Outside.L_meta_135855 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5288731340 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_135855.witness, PEqualNP.Outside.L_meta_135855.basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
