import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65558_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [10, 20]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [15, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359365 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65558_aux

theorem PEqualNP.Outside.L_meta_65558 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359365 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65558_aux.C, PEqualNP.Outside.L_meta_65558_aux.fan, PEqualNP.Outside.L_meta_65558_aux.back, by decide, PEqualNP.Outside.L_meta_65558_aux.rep⟩
