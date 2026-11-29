import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63660_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [14, 19]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [20, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133351 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63660_aux

theorem PEqualNP.Outside.L_meta_63660 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133351 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63660_aux.C, PEqualNP.Outside.L_meta_63660_aux.fan, PEqualNP.Outside.L_meta_63660_aux.back, by decide, PEqualNP.Outside.L_meta_63660_aux.rep⟩
