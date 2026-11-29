import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73691
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[2, 3]⟩, ⟨.or,[7, 8]⟩, ⟨.and,[10, 11]⟩, ⟨.or,[6, 7]⟩, ⟨.or,[13, 9]⟩, ⟨.and,[4, 14]⟩, ⟨.or,[0, 1]⟩, ⟨.or,[16, 3]⟩, ⟨.or,[6, 8]⟩, ⟨.and,[17, 18]⟩, ⟨.or,[12, 15]⟩, ⟨.or,[20, 19]⟩, ⟨.or,[21, 5]⟩],22⟩
theorem ops : Monotone2 sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 10 sol := by
  intro j hj
  change j<13 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_73691
open PEqualNP.Outside.L_meta_73691 in
theorem PEqualNP.Outside.L_meta_73691 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622443 (5 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
