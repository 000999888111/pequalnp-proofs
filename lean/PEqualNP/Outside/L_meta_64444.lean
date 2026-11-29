import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64444_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18230502 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64444_aux

theorem PEqualNP.Outside.L_meta_64444 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18230502 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64444_aux.C, PEqualNP.Outside.L_meta_64444_aux.fan, PEqualNP.Outside.L_meta_64444_aux.back, by decide, PEqualNP.Outside.L_meta_64444_aux.rep⟩
