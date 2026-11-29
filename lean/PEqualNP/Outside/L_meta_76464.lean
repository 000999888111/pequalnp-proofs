import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76464

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : Circuit := ⟨[⟨.or, [1, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [15, 17]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 23]⟩], 24⟩

theorem fan : Monotone2 W := by
  intro g hg
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51580733216 (6 * i.val + j.val)) W := by decide +kernel

theorem aux : True := trivial
theorem rb : NestedCover.ReadsBack 12 W := by unfold NestedCover.ReadsBack; decide +kernel

end PEqualNP.Outside.L_meta_76464

theorem PEqualNP.Outside.L_meta_76464 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51580733216 (6 * i.val + j.val)) C :=
  ⟨L_meta_76464.W, L_meta_76464.fan, L_meta_76464.rb, by decide, L_meta_76464.rep⟩
