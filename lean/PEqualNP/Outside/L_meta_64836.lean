import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64836_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [17, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18328804 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64836_aux

theorem PEqualNP.Outside.L_meta_64836 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18328804 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64836_aux.C, PEqualNP.Outside.L_meta_64836_aux.fan, PEqualNP.Outside.L_meta_64836_aux.back, by decide, PEqualNP.Outside.L_meta_64836_aux.rep⟩
