import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74983

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : Circuit := ⟨[⟨.and, [3, 7]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

theorem fan : FanInTwo W := by
  intro g hg
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32672865 (5 * i.val + j.val)) W := by decide +kernel

theorem aux : True := trivial
theorem rb : NestedCover.ReadsBack 10 W := by unfold NestedCover.ReadsBack; decide +kernel

end PEqualNP.Outside.L_meta_74983

theorem PEqualNP.Outside.L_meta_74983 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32672865 (5 * i.val + j.val)) C :=
  ⟨L_meta_74983.W, L_meta_74983.fan, L_meta_74983.rb, by decide, L_meta_74983.rep⟩
