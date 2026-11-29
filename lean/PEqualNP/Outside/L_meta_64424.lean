import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64424_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229478 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64424_aux

theorem PEqualNP.Outside.L_meta_64424 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229478 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64424_aux.C, PEqualNP.Outside.L_meta_64424_aux.fan, PEqualNP.Outside.L_meta_64424_aux.back, by decide, PEqualNP.Outside.L_meta_64424_aux.rep⟩
