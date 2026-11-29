import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_62468
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or,[1,2]⟩, ⟨.or,[0,10]⟩, ⟨.or,[5,6]⟩,
  ⟨.and,[11,12]⟩, ⟨.and,[10,7]⟩, ⟨.or,[13,14]⟩, ⟨.or,[3,4]⟩,
  ⟨.and,[16,8]⟩, ⟨.or,[15,17]⟩], 18⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_nine : ∃ C : Circuit,
  Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 9 ∧
  Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8658147 (5 * i.val + j.val)) C := by
  exact ⟨witness, mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_62468

theorem PEqualNP.Outside.L_meta_62468 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8658147 (5 * i.val + j.val)) C) := by
  exact PEqualNP.Outside.L_meta_62468.witness_nine
