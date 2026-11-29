import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_66570
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or,[0,1]⟩, ⟨.or,[12,5]⟩, ⟨.or,[12,2]⟩,
  ⟨.or,[1,2]⟩, ⟨.or,[15,3]⟩, ⟨.or,[0,3]⟩, ⟨.and,[17,6]⟩,
  ⟨.and,[13,7]⟩, ⟨.and,[14,8]⟩, ⟨.and,[16,9]⟩, ⟨.or,[18,19]⟩,
  ⟨.or,[20,21]⟩, ⟨.or,[22,23]⟩, ⟨.or,[24,11]⟩], 25⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_fourteen : ∃ C : Circuit,
  Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 14 ∧
  Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37055024039 (6 * i.val + j.val)) C := by
  exact ⟨witness, mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_66570

theorem PEqualNP.Outside.L_meta_66570 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37055024039 (6 * i.val + j.val)) C) := by
  exact PEqualNP.Outside.L_meta_66570.witness_fourteen
