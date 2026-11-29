import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73035

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [12, 20]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 W := by
  intro g hg
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658279 (5 * i.val + j.val)) W := by decide +kernel

theorem aux : True := trivial
theorem rb : NestedCover.ReadsBack 10 W := by unfold NestedCover.ReadsBack; decide +kernel

end PEqualNP.Outside.L_meta_73035

theorem PEqualNP.Outside.L_meta_73035 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658279 (5 * i.val + j.val)) C :=
  ⟨L_meta_73035.W, L_meta_73035.fan, L_meta_73035.rb, by decide, L_meta_73035.rep⟩
