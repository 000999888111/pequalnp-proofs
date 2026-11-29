import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65292_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [2, 18]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [15, 21]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [22, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447175 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65292_aux

theorem PEqualNP.Outside.L_meta_65292 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447175 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65292_aux.C, PEqualNP.Outside.L_meta_65292_aux.fan, PEqualNP.Outside.L_meta_65292_aux.back, by decide, PEqualNP.Outside.L_meta_65292_aux.rep⟩
