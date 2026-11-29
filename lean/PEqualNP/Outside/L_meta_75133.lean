import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75133

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : Circuit := ⟨[⟨.not, [9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [4, 12]⟩], 13⟩

theorem fan : FanInTwo W := by
  intro g hg
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013231 (5 * i.val + j.val)) W := by decide +kernel

theorem aux : True := trivial
theorem rb : NestedCover.ReadsBack 10 W := by unfold NestedCover.ReadsBack; decide +kernel

end PEqualNP.Outside.L_meta_75133

theorem PEqualNP.Outside.L_meta_75133 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013231 (5 * i.val + j.val)) C :=
  ⟨L_meta_75133.W, L_meta_75133.fan, L_meta_75133.rb, by decide, L_meta_75133.rep⟩
