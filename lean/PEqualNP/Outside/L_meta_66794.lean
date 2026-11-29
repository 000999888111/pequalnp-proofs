import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_66794
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or,[10,11]⟩, ⟨.or,[7,12]⟩, ⟨.or,[13,9]⟩,
  ⟨.or,[13,8]⟩, ⟨.or,[6,8]⟩, ⟨.or,[16,9]⟩, ⟨.or,[16,7]⟩,
  ⟨.or,[9,10]⟩, ⟨.or,[18,19]⟩, ⟨.or,[3,5]⟩, ⟨.and,[0,14]⟩,
  ⟨.and,[1,15]⟩, ⟨.and,[2,17]⟩, ⟨.and,[4,18]⟩, ⟨.and,[21,20]⟩,
  ⟨.or,[22,23]⟩, ⟨.or,[24,25]⟩, ⟨.or,[27,28]⟩, ⟨.or,[29,26]⟩], 30⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_nineteen : ∃ C : Circuit,
  Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 19 ∧
  Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33411620282 (6 * i.val + j.val)) C := by
  exact ⟨witness, mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_66794

theorem PEqualNP.Outside.L_meta_66794 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33411620282 (6 * i.val + j.val)) C) := by
  obtain ⟨C, mono, back, size, computes⟩ := PEqualNP.Outside.L_meta_66794.witness_nineteen
  exact ⟨C, mono, back, by omega, computes⟩
