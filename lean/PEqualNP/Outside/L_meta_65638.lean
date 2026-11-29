import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65638_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [10, 18]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [9, 17]⟩, ⟨.or, [0, 17]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [21, 24]⟩], 25⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361543 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65638_aux

theorem PEqualNP.Outside.L_meta_65638 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361543 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65638_aux.C, PEqualNP.Outside.L_meta_65638_aux.fan, PEqualNP.Outside.L_meta_65638_aux.back, by decide, PEqualNP.Outside.L_meta_65638_aux.rep⟩
