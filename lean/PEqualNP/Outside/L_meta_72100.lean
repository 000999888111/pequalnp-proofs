import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72100
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.and,[2, 9]⟩, ⟨.or,[7, 8]⟩, ⟨.and,[3, 11]⟩, ⟨.or,[5, 6]⟩, ⟨.or,[13, 8]⟩, ⟨.and,[4, 14]⟩, ⟨.or,[0, 1]⟩, ⟨.or,[6, 9]⟩, ⟨.and,[16, 17]⟩, ⟨.or,[10, 12]⟩, ⟨.or,[19, 15]⟩, ⟨.or,[20, 18]⟩, ⟨.not,[21]⟩],22⟩
theorem ops : FanInTwo sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 10 sol := by
  intro j hj
  change j<13 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_72100
open PEqualNP.Outside.L_meta_72100 in
theorem PEqualNP.Outside.L_meta_72100 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609901 (5 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
