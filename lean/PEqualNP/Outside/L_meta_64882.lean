import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64882_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331875 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64882_aux

theorem PEqualNP.Outside.L_meta_64882 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331875 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64882_aux.C, PEqualNP.Outside.L_meta_64882_aux.fan, PEqualNP.Outside.L_meta_64882_aux.back, by decide, PEqualNP.Outside.L_meta_64882_aux.rep⟩
