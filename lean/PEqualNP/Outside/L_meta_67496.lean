import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_67496
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or,[9,11]⟩, ⟨.or,[6,7]⟩, ⟨.or,[8,11]⟩,
  ⟨.or,[12,13]⟩, ⟨.or,[14,10]⟩, ⟨.or,[13,14]⟩, ⟨.or,[12,7]⟩,
  ⟨.or,[18,8]⟩, ⟨.and,[0,15]⟩, ⟨.and,[1,12]⟩, ⟨.and,[2,9]⟩,
  ⟨.and,[3,16]⟩, ⟨.and,[4,17]⟩, ⟨.and,[5,19]⟩, ⟨.or,[20,21]⟩,
  ⟨.or,[22,23]⟩, ⟨.or,[24,25]⟩, ⟨.or,[26,27]⟩, ⟨.or,[29,28]⟩], 30⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_nineteen : ∃ C : Circuit,
  Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 19 ∧
  Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50060102187 (6 * i.val + j.val)) C := by
  exact ⟨witness, mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_67496

theorem PEqualNP.Outside.L_meta_67496 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50060102187 (6 * i.val + j.val)) C) := by
  obtain ⟨C, mono, back, size, computes⟩ := PEqualNP.Outside.L_meta_67496.witness_nineteen
  exact ⟨C, mono, back, by omega, computes⟩
