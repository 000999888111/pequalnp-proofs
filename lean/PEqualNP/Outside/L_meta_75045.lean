import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75045

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : Circuit := ⟨[⟨.and, [3, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [4, 16]⟩], 17⟩

theorem fan : FanInTwo W := by
  intro g hg
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873571 (5 * i.val + j.val)) W := by decide +kernel

theorem aux : True := trivial
theorem rb : NestedCover.ReadsBack 10 W := by unfold NestedCover.ReadsBack; decide +kernel

end PEqualNP.Outside.L_meta_75045

theorem PEqualNP.Outside.L_meta_75045 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873571 (5 * i.val + j.val)) C :=
  ⟨L_meta_75045.W, L_meta_75045.fan, L_meta_75045.rb, by decide, L_meta_75045.rep⟩
