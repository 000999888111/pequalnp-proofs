import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70446
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[1, 2]⟩, ⟨.and,[10, 8]⟩, ⟨.or,[6, 7]⟩, ⟨.and,[3, 12]⟩, ⟨.or,[11, 13]⟩, ⟨.or,[14, 0]⟩, ⟨.or,[15, 9]⟩, ⟨.not,[16]⟩],17⟩
theorem ops : FanInTwo sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 10 sol := by
  intro j hj
  change j<8 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_70446
open PEqualNP.Outside.L_meta_70446 in
theorem PEqualNP.Outside.L_meta_70446 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030944 (5 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
