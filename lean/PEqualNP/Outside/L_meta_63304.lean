import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63304_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [10, 19]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [15, 21]⟩, ⟨.or, [10, 19]⟩, ⟨.and, [22, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117539 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63304_aux

theorem PEqualNP.Outside.L_meta_63304 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117539 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63304_aux.C, PEqualNP.Outside.L_meta_63304_aux.fan, PEqualNP.Outside.L_meta_63304_aux.back, by decide, PEqualNP.Outside.L_meta_63304_aux.rep⟩
