import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75051

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : Circuit := ⟨[⟨.and, [3, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [18]⟩, ⟨.and, [17, 19]⟩], 20⟩

theorem fan : FanInTwo W := by
  intro g hg
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873637 (5 * i.val + j.val)) W := by decide +kernel

theorem aux : True := trivial
theorem rb : NestedCover.ReadsBack 10 W := by unfold NestedCover.ReadsBack; decide +kernel

end PEqualNP.Outside.L_meta_75051

theorem PEqualNP.Outside.L_meta_75051 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873637 (5 * i.val + j.val)) C :=
  ⟨L_meta_75051.W, L_meta_75051.fan, L_meta_75051.rb, by decide, L_meta_75051.rep⟩
