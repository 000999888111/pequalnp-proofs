import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63614_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [4, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [16, 20]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [22, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096418 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63614_aux

theorem PEqualNP.Outside.L_meta_63614 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096418 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63614_aux.C, PEqualNP.Outside.L_meta_63614_aux.fan, PEqualNP.Outside.L_meta_63614_aux.back, by decide, PEqualNP.Outside.L_meta_63614_aux.rep⟩
