import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72611

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [5, 19]⟩, ⟨.or, [12, 18]⟩, ⟨.or, [0, 17]⟩, ⟨.or, [20, 22]⟩, ⟨.and, [21, 23]⟩], 24⟩

theorem fan : Monotone2 W := by
  intro g hg
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495822 (5 * i.val + j.val)) W := by decide +kernel

theorem aux : True := trivial
theorem rb : NestedCover.ReadsBack 10 W := by unfold NestedCover.ReadsBack; decide +kernel

end PEqualNP.Outside.L_meta_72611

theorem PEqualNP.Outside.L_meta_72611 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495822 (5 * i.val + j.val)) C :=
  ⟨L_meta_72611.W, L_meta_72611.fan, L_meta_72611.rb, by decide, L_meta_72611.rep⟩
