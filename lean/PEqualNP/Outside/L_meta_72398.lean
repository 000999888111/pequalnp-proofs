import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72398
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.and,[6, 3]⟩, ⟨.and,[5, 4]⟩, ⟨.or,[0, 1]⟩, ⟨.and,[9, 12]⟩, ⟨.or,[0, 2]⟩, ⟨.and,[7, 14]⟩, ⟨.not,[12]⟩, ⟨.and,[8, 16]⟩, ⟨.or,[10, 11]⟩, ⟨.or,[18, 13]⟩, ⟨.or,[19, 15]⟩, ⟨.or,[20, 17]⟩, ⟨.not,[21]⟩],22⟩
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
end PEqualNP.Outside.L_meta_72398
open PEqualNP.Outside.L_meta_72398 in
theorem PEqualNP.Outside.L_meta_72398 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776747 (5 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
