import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64308_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [4, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [10, 19]⟩, ⟨.and, [20, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162915 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64308_aux

theorem PEqualNP.Outside.L_meta_64308 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162915 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64308_aux.C, PEqualNP.Outside.L_meta_64308_aux.fan, PEqualNP.Outside.L_meta_64308_aux.back, by decide, PEqualNP.Outside.L_meta_64308_aux.rep⟩
