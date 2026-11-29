import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69434
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.and,[1, 10]⟩, ⟨.or,[7, 11]⟩, ⟨.and,[5, 13]⟩, ⟨.or,[6, 8]⟩, ⟨.or,[15, 10]⟩, ⟨.and,[4, 16]⟩, ⟨.or,[1, 2]⟩, ⟨.or,[18, 3]⟩, ⟨.or,[8, 11]⟩, ⟨.and,[19, 20]⟩, ⟨.or,[18, 0]⟩, ⟨.or,[22, 5]⟩, ⟨.and,[23, 9]⟩, ⟨.or,[12, 14]⟩, ⟨.or,[25, 17]⟩, ⟨.or,[26, 21]⟩, ⟨.or,[27, 24]⟩],28⟩
theorem ops : Monotone2 sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 12 sol := by
  intro j hj
  change j<17 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_69434
open PEqualNP.Outside.L_meta_69434 in
theorem PEqualNP.Outside.L_meta_69434 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45459099400 (6 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
