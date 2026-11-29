import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66820
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[4, 5]⟩, ⟨.or,[7, 11]⟩, ⟨.and,[5, 7]⟩, ⟨.or,[0, 1]⟩, ⟨.and,[15, 9]⟩, ⟨.or,[13, 10]⟩, ⟨.and,[3, 17]⟩, ⟨.or,[13, 6]⟩, ⟨.or,[19, 9]⟩, ⟨.and,[2, 20]⟩, ⟨.or,[12, 0]⟩, ⟨.or,[8, 10]⟩, ⟨.and,[22, 23]⟩, ⟨.or,[12, 1]⟩, ⟨.or,[6, 8]⟩, ⟨.and,[25, 26]⟩, ⟨.or,[14, 16]⟩, ⟨.or,[28, 18]⟩, ⟨.or,[29, 21]⟩, ⟨.or,[30, 24]⟩, ⟨.or,[31, 27]⟩],32⟩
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
end PEqualNP.Outside.L_meta_66820
open PEqualNP.Outside.L_meta_66820 in
theorem PEqualNP.Outside.L_meta_66820 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25061667676 (6 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
