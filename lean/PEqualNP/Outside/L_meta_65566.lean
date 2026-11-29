import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65566_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [4, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [4, 16]⟩, ⟨.and, [19, 20]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359395 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65566_aux

theorem PEqualNP.Outside.L_meta_65566 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359395 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65566_aux.C, PEqualNP.Outside.L_meta_65566_aux.fan, PEqualNP.Outside.L_meta_65566_aux.back, by decide, PEqualNP.Outside.L_meta_65566_aux.rep⟩
