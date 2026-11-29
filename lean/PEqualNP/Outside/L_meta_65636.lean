import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65636_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [16, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361542 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65636_aux

theorem PEqualNP.Outside.L_meta_65636 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361542 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65636_aux.C, PEqualNP.Outside.L_meta_65636_aux.fan, PEqualNP.Outside.L_meta_65636_aux.back, by decide, PEqualNP.Outside.L_meta_65636_aux.rep⟩
