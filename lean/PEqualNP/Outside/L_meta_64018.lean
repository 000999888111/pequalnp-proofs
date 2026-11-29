import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_64018
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or,[1,2]⟩, ⟨.or,[10,3]⟩, ⟨.or,[11,0]⟩,
  ⟨.or,[5,6]⟩, ⟨.and,[12,13]⟩, ⟨.and,[11,7]⟩, ⟨.and,[3,8]⟩,
  ⟨.and,[4,9]⟩, ⟨.or,[14,15]⟩, ⟨.or,[16,17]⟩, ⟨.or,[18,19]⟩], 20⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eleven : ∃ C : Circuit,
  Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 11 ∧
  Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17276131 (5 * i.val + j.val)) C := by
  exact ⟨witness, mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_64018

theorem PEqualNP.Outside.L_meta_64018 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17276131 (5 * i.val + j.val)) C) := by
  obtain ⟨C, mono, back, size, computes⟩ := PEqualNP.Outside.L_meta_64018.witness_eleven
  exact ⟨C, mono, back, by omega, computes⟩
