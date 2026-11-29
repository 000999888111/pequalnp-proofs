import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62798
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[1, 2]⟩, ⟨.and,[10, 7]⟩, ⟨.or,[0, 2]⟩, ⟨.or,[5, 6]⟩, ⟨.and,[12, 13]⟩, ⟨.or,[3, 4]⟩, ⟨.or,[5, 8]⟩, ⟨.and,[15, 16]⟩, ⟨.or,[11, 14]⟩, ⟨.or,[18, 17]⟩],19⟩
theorem ops : Monotone2 sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 10 sol := by
  intro j hj
  change j<10 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_62798
open PEqualNP.Outside.L_meta_62798 in
theorem PEqualNP.Outside.L_meta_62798 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739395 (5 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
