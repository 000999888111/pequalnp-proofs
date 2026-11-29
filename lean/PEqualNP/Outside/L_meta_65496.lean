import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65496
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[0, 2]⟩, ⟨.or,[5, 6]⟩, ⟨.and,[10, 11]⟩, ⟨.or,[1, 2]⟩, ⟨.or,[6, 7]⟩, ⟨.and,[13, 14]⟩, ⟨.or,[5, 7]⟩, ⟨.or,[16, 8]⟩, ⟨.and,[3, 17]⟩, ⟨.or,[11, 9]⟩, ⟨.and,[4, 19]⟩, ⟨.or,[12, 15]⟩, ⟨.or,[21, 18]⟩, ⟨.or,[22, 20]⟩],23⟩
theorem ops : Monotone2 sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 10 sol := by
  intro j hj
  change j<14 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_65496
open PEqualNP.Outside.L_meta_65496 in
theorem PEqualNP.Outside.L_meta_65496 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356291 (5 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
