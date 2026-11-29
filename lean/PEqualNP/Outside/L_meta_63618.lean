import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63618_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [6, 18]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [16, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096420 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63618_aux

theorem PEqualNP.Outside.L_meta_63618 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096420 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63618_aux.C, PEqualNP.Outside.L_meta_63618_aux.fan, PEqualNP.Outside.L_meta_63618_aux.back, by decide, PEqualNP.Outside.L_meta_63618_aux.rep⟩
