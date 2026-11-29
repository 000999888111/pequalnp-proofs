import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67922
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[1, 3]⟩, ⟨.and,[12, 11]⟩, ⟨.or,[7, 10]⟩, ⟨.and,[4, 14]⟩, ⟨.or,[0, 5]⟩, ⟨.or,[14, 8]⟩, ⟨.and,[16, 17]⟩, ⟨.or,[1, 2]⟩, ⟨.or,[19, 5]⟩, ⟨.or,[6, 10]⟩, ⟨.and,[20, 21]⟩, ⟨.or,[13, 15]⟩, ⟨.or,[23, 18]⟩, ⟨.or,[24, 22]⟩],25⟩
theorem ops : Monotone2 sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 12 sol := by
  intro j hj
  change j<14 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_67922
open PEqualNP.Outside.L_meta_67922 in
theorem PEqualNP.Outside.L_meta_67922 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25006513238 (6 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
