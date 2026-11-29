import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65324_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [12, 19]⟩, ⟨.or, [10, 20]⟩, ⟨.and, [18, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19448167 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65324_aux

theorem PEqualNP.Outside.L_meta_65324 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19448167 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65324_aux.C, PEqualNP.Outside.L_meta_65324_aux.fan, PEqualNP.Outside.L_meta_65324_aux.back, by decide, PEqualNP.Outside.L_meta_65324_aux.rep⟩
