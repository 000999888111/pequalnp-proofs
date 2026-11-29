import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75064

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [13]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [18, 19]⟩], 20⟩

theorem fan : FanInTwo W := by
  intro g hg
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32875751 (5 * i.val + j.val)) W := by decide +kernel

theorem aux : True := trivial
theorem rb : NestedCover.ReadsBack 10 W := by unfold NestedCover.ReadsBack; decide +kernel

end PEqualNP.Outside.L_meta_75064

theorem PEqualNP.Outside.L_meta_75064 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32875751 (5 * i.val + j.val)) C :=
  ⟨L_meta_75064.W, L_meta_75064.fan, L_meta_75064.rb, by decide, L_meta_75064.rep⟩
