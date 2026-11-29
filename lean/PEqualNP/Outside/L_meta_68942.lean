import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68942
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[0, 2]⟩, ⟨.or,[6, 9]⟩, ⟨.or,[7, 11]⟩, ⟨.or,[9, 11]⟩, ⟨.and,[0, 6]⟩, ⟨.and,[12, 14]⟩, ⟨.or,[15, 8]⟩, ⟨.and,[4, 18]⟩, ⟨.or,[13, 14]⟩, ⟨.and,[3, 20]⟩, ⟨.or,[1, 5]⟩, ⟨.or,[13, 10]⟩, ⟨.and,[22, 23]⟩, ⟨.or,[12, 5]⟩, ⟨.or,[8, 10]⟩, ⟨.and,[25, 26]⟩, ⟨.or,[16, 17]⟩, ⟨.or,[28, 19]⟩, ⟨.or,[29, 21]⟩, ⟨.or,[30, 24]⟩, ⟨.or,[31, 27]⟩],32⟩
theorem ops : Monotone2 sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 12 sol := by
  intro j hj
  change j<21 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_68942
open PEqualNP.Outside.L_meta_68942 in
theorem PEqualNP.Outside.L_meta_68942 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31888205431 (6 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
