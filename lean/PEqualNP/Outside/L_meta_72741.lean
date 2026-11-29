import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72741

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [5, 19]⟩], 20⟩

theorem fan : Monotone2 W := by
  intro g hg
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561315 (5 * i.val + j.val)) W := by decide +kernel

theorem aux : True := trivial
theorem rb : NestedCover.ReadsBack 10 W := by unfold NestedCover.ReadsBack; decide +kernel

end PEqualNP.Outside.L_meta_72741

theorem PEqualNP.Outside.L_meta_72741 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561315 (5 * i.val + j.val)) C :=
  ⟨L_meta_72741.W, L_meta_72741.fan, L_meta_72741.rb, by decide, L_meta_72741.rep⟩
