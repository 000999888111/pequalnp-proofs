import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63748
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[3, 4]⟩, ⟨.or,[10, 2]⟩, ⟨.or,[5, 8]⟩, ⟨.and,[11, 12]⟩, ⟨.or,[10, 0]⟩, ⟨.or,[14, 1]⟩, ⟨.or,[6, 7]⟩, ⟨.and,[15, 16]⟩, ⟨.or,[13, 17]⟩],18⟩
theorem ops : Monotone2 sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 10 sol := by
  intro j hj
  change j<9 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_63748
open PEqualNP.Outside.L_meta_63748 in
theorem PEqualNP.Outside.L_meta_63748 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229574 (5 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
