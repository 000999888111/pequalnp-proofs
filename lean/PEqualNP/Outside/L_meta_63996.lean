import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63996_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [11, 19]⟩, ⟨.and, [12, 18]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17249639 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63996_aux

theorem PEqualNP.Outside.L_meta_63996 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17249639 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63996_aux.C, PEqualNP.Outside.L_meta_63996_aux.fan, PEqualNP.Outside.L_meta_63996_aux.back, by decide, PEqualNP.Outside.L_meta_63996_aux.rep⟩
