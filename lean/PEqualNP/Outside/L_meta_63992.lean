import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63992_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [13, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214694 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63992_aux

theorem PEqualNP.Outside.L_meta_63992 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214694 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63992_aux.C, PEqualNP.Outside.L_meta_63992_aux.fan, PEqualNP.Outside.L_meta_63992_aux.back, by decide, PEqualNP.Outside.L_meta_63992_aux.rep⟩
