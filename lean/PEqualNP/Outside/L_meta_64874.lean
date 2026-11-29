import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64874_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331843 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64874_aux

theorem PEqualNP.Outside.L_meta_64874 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331843 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64874_aux.C, PEqualNP.Outside.L_meta_64874_aux.fan, PEqualNP.Outside.L_meta_64874_aux.back, by decide, PEqualNP.Outside.L_meta_64874_aux.rep⟩
