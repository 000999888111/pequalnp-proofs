import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124674

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [14, 18]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [19, 20]⟩, ⟨.not, [21]⟩], 22⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_124674

theorem PEqualNP.Outside.L_meta_124674 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21608877 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_124674.witness, PEqualNP.Outside.L_meta_124674.basis, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
