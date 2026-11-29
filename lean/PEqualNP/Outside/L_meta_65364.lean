import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65364
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[6, 9]⟩, ⟨.and,[4, 10]⟩, ⟨.or,[2, 3]⟩, ⟨.or,[5, 9]⟩, ⟨.and,[12, 13]⟩, ⟨.or,[0, 1]⟩, ⟨.or,[5, 6]⟩, ⟨.or,[16, 7]⟩, ⟨.and,[15, 17]⟩, ⟨.or,[17, 8]⟩, ⟨.and,[1, 19]⟩, ⟨.or,[11, 14]⟩, ⟨.or,[21, 18]⟩, ⟨.or,[22, 20]⟩],23⟩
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
end PEqualNP.Outside.L_meta_65364
open PEqualNP.Outside.L_meta_65364 in
theorem PEqualNP.Outside.L_meta_65364 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449319 (5 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
