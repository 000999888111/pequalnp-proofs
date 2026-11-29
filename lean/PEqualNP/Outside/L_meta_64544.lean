import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64544_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292963 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64544_aux

theorem PEqualNP.Outside.L_meta_64544 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292963 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64544_aux.C, PEqualNP.Outside.L_meta_64544_aux.fan, PEqualNP.Outside.L_meta_64544_aux.back, by decide, PEqualNP.Outside.L_meta_64544_aux.rep⟩
