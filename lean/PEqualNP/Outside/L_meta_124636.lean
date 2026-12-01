import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124636

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [12, 18]⟩, ⟨.or, [14, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_124636

theorem PEqualNP.Outside.L_meta_124636 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493638 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_124636.witness, PEqualNP.Outside.L_meta_124636.basis, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
