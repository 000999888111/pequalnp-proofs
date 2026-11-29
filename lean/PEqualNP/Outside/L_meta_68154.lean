import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68154
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[2, 5]⟩, ⟨.and,[12, 11]⟩, ⟨.or,[0, 2]⟩, ⟨.or,[7, 8]⟩, ⟨.and,[14, 15]⟩, ⟨.or,[1, 4]⟩, ⟨.or,[9, 11]⟩, ⟨.and,[17, 18]⟩, ⟨.or,[0, 1]⟩, ⟨.or,[20, 3]⟩, ⟨.or,[21, 5]⟩, ⟨.and,[22, 6]⟩, ⟨.or,[3, 4]⟩, ⟨.or,[24, 5]⟩, ⟨.or,[7, 10]⟩, ⟨.and,[25, 26]⟩, ⟨.or,[13, 16]⟩, ⟨.or,[28, 19]⟩, ⟨.or,[29, 23]⟩, ⟨.or,[30, 27]⟩],31⟩
theorem ops : Monotone2 sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 12 sol := by
  intro j hj
  change j<20 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_68154
open PEqualNP.Outside.L_meta_68154 in
theorem PEqualNP.Outside.L_meta_68154 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55739050567 (6 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
