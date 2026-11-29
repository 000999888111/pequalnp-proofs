import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63302_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [16, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117537 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63302_aux

theorem PEqualNP.Outside.L_meta_63302 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117537 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63302_aux.C, PEqualNP.Outside.L_meta_63302_aux.fan, PEqualNP.Outside.L_meta_63302_aux.back, by decide, PEqualNP.Outside.L_meta_63302_aux.rep⟩
