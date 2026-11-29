import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65576_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [5, 18]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359431 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65576_aux

theorem PEqualNP.Outside.L_meta_65576 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359431 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65576_aux.C, PEqualNP.Outside.L_meta_65576_aux.fan, PEqualNP.Outside.L_meta_65576_aux.back, by decide, PEqualNP.Outside.L_meta_65576_aux.rep⟩
