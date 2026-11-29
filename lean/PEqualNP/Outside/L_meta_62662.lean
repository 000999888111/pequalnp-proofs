import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62662
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[5, 8]⟩, ⟨.and,[4, 10]⟩, ⟨.or,[0, 3]⟩, ⟨.or,[5, 6]⟩, ⟨.and,[12, 13]⟩, ⟨.or,[1, 2]⟩, ⟨.or,[15, 3]⟩, ⟨.or,[6, 7]⟩, ⟨.and,[16, 17]⟩, ⟨.or,[11, 14]⟩, ⟨.or,[19, 18]⟩],20⟩
theorem ops : Monotone2 sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 10 sol := by
  intro j hj
  change j<11 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_62662
open PEqualNP.Outside.L_meta_62662 in
theorem PEqualNP.Outside.L_meta_62662 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672899 (5 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
