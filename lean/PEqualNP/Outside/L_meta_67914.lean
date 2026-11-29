import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_67914
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or,[8,11]⟩, ⟨.or,[12,10]⟩, ⟨.or,[6,10]⟩,
  ⟨.or,[6,9]⟩, ⟨.or,[12,15]⟩, ⟨.or,[7,9]⟩, ⟨.and,[0,13]⟩,
  ⟨.and,[1,11]⟩, ⟨.and,[2,14]⟩, ⟨.and,[3,16]⟩, ⟨.and,[5,17]⟩,
  ⟨.or,[18,19]⟩, ⟨.or,[20,21]⟩, ⟨.or,[22,4]⟩, ⟨.or,[23,24]⟩,
  ⟨.or,[26,25]⟩], 27⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_sixteen : ∃ C : Circuit,
  Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 16 ∧
  Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11806251060 (6 * i.val + j.val)) C := by
  exact ⟨witness, mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_67914

theorem PEqualNP.Outside.L_meta_67914 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11806251060 (6 * i.val + j.val)) C) := by
  exact PEqualNP.Outside.L_meta_67914.witness_sixteen
