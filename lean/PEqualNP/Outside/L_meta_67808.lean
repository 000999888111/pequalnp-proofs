import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_67808
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or,[9,11]⟩, ⟨.or,[12,10]⟩, ⟨.or,[6,8]⟩,
  ⟨.or,[14,9]⟩, ⟨.or,[6,7]⟩, ⟨.or,[16,11]⟩, ⟨.or,[3,5]⟩,
  ⟨.and,[0,17]⟩, ⟨.and,[1,8]⟩, ⟨.and,[2,15]⟩, ⟨.and,[18,12]⟩,
  ⟨.and,[4,13]⟩, ⟨.or,[19,20]⟩, ⟨.or,[21,22]⟩, ⟨.or,[24,25]⟩,
  ⟨.or,[26,23]⟩], 27⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_sixteen : ∃ C : Circuit,
  Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 16 ∧
  Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43899736355 (6 * i.val + j.val)) C := by
  exact ⟨witness, mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_67808

theorem PEqualNP.Outside.L_meta_67808 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43899736355 (6 * i.val + j.val)) C) := by
  exact PEqualNP.Outside.L_meta_67808.witness_sixteen
