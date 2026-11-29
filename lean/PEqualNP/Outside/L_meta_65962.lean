import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65962_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 19]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20427046 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65962_aux

theorem PEqualNP.Outside.L_meta_65962 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20427046 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65962_aux.C, PEqualNP.Outside.L_meta_65962_aux.fan, PEqualNP.Outside.L_meta_65962_aux.back, by decide, PEqualNP.Outside.L_meta_65962_aux.rep⟩
