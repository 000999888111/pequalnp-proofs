import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66984
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def sol : Circuit := ⟨[⟨.or,[7, 10]⟩, ⟨.and,[4, 12]⟩, ⟨.or,[6, 8]⟩, ⟨.or,[14, 11]⟩, ⟨.and,[0, 15]⟩, ⟨.or,[1, 3]⟩, ⟨.or,[6, 9]⟩, ⟨.or,[18, 11]⟩, ⟨.and,[17, 19]⟩, ⟨.or,[2, 3]⟩, ⟨.or,[8, 9]⟩, ⟨.or,[22, 10]⟩, ⟨.and,[21, 23]⟩, ⟨.or,[12, 14]⟩, ⟨.and,[5, 25]⟩, ⟨.or,[13, 16]⟩, ⟨.or,[27, 20]⟩, ⟨.or,[28, 24]⟩, ⟨.or,[29, 26]⟩],30⟩
theorem ops : Monotone2 sol := by
  intro g hg
  simp only [sol,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp
theorem back : ReadsBack 12 sol := by
  intro j hj
  change j<19 at hj
  intro i hi
  interval_cases j <;> simp [sol, gateAt] at hi <;> omega
end PEqualNP.Outside.L_meta_66984
open PEqualNP.Outside.L_meta_66984 in
theorem PEqualNP.Outside.L_meta_66984 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25014159973 (6 * i.val + j.val)) C) := by
  exact ⟨sol,ops,back,by decide +kernel,by intro i j; revert i j; decide +kernel⟩
