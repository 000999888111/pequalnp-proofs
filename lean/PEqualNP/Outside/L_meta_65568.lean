import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65568_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [4, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [11, 20]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [19, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359396 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65568_aux

theorem PEqualNP.Outside.L_meta_65568 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359396 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65568_aux.C, PEqualNP.Outside.L_meta_65568_aux.fan, PEqualNP.Outside.L_meta_65568_aux.back, by decide, PEqualNP.Outside.L_meta_65568_aux.rep⟩
