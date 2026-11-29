import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65302_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [5, 19]⟩, ⟨.and, [11, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447207 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65302_aux

theorem PEqualNP.Outside.L_meta_65302 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447207 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65302_aux.C, PEqualNP.Outside.L_meta_65302_aux.fan, PEqualNP.Outside.L_meta_65302_aux.back, by decide, PEqualNP.Outside.L_meta_65302_aux.rep⟩
