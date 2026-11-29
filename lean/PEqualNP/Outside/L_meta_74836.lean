import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74836

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : Circuit := ⟨[⟨.and, [2, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [15, 17]⟩, ⟨.not, [12]⟩, ⟨.or, [16, 19]⟩, ⟨.and, [18, 20]⟩], 21⟩

theorem fan : FanInTwo W := by
  intro g hg
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057641 (5 * i.val + j.val)) W := by decide +kernel

theorem aux : True := trivial
theorem rb : NestedCover.ReadsBack 10 W := by unfold NestedCover.ReadsBack; decide +kernel

end PEqualNP.Outside.L_meta_74836

theorem PEqualNP.Outside.L_meta_74836 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057641 (5 * i.val + j.val)) C :=
  ⟨L_meta_74836.W, L_meta_74836.fan, L_meta_74836.rb, by decide, L_meta_74836.rep⟩
