import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_64266
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or,[0,2]⟩, ⟨.or,[5,6]⟩, ⟨.and,[10,11]⟩,
  ⟨.or,[1,2]⟩, ⟨.or,[5,7]⟩, ⟨.and,[13,14]⟩, ⟨.or,[6,8]⟩,
  ⟨.and,[3,16]⟩, ⟨.or,[5,9]⟩, ⟨.and,[4,18]⟩, ⟨.or,[12,15]⟩,
  ⟨.or,[17,19]⟩, ⟨.or,[20,21]⟩], 22⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_thirteen : ∃ C : Circuit,
  Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 13 ∧
  Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160803 (5 * i.val + j.val)) C := by
  exact ⟨witness, mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_64266

theorem PEqualNP.Outside.L_meta_64266 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160803 (5 * i.val + j.val)) C) := by
  obtain ⟨C, mono, back, size, computes⟩ := PEqualNP.Outside.L_meta_64266.witness_thirteen
  exact ⟨C, mono, back, by omega, computes⟩
