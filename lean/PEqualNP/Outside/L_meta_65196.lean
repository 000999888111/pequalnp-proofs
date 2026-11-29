import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65196_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [19, 21]⟩, ⟨.or, [16, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444071 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65196_aux

theorem PEqualNP.Outside.L_meta_65196 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444071 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65196_aux.C, PEqualNP.Outside.L_meta_65196_aux.fan, PEqualNP.Outside.L_meta_65196_aux.back, by decide, PEqualNP.Outside.L_meta_65196_aux.rep⟩
