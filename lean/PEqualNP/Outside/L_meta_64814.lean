import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64814_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 17]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [13, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [16, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327779 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64814_aux

theorem PEqualNP.Outside.L_meta_64814 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327779 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64814_aux.C, PEqualNP.Outside.L_meta_64814_aux.fan, PEqualNP.Outside.L_meta_64814_aux.back, by decide, PEqualNP.Outside.L_meta_64814_aux.rep⟩
