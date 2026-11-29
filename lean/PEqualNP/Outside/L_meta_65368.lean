import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65368_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [5, 19]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [20, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449326 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65368_aux

theorem PEqualNP.Outside.L_meta_65368 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449326 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65368_aux.C, PEqualNP.Outside.L_meta_65368_aux.fan, PEqualNP.Outside.L_meta_65368_aux.back, by decide, PEqualNP.Outside.L_meta_65368_aux.rep⟩
