import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65188_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [2, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19442917 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65188_aux

theorem PEqualNP.Outside.L_meta_65188 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19442917 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65188_aux.C, PEqualNP.Outside.L_meta_65188_aux.fan, PEqualNP.Outside.L_meta_65188_aux.back, by decide, PEqualNP.Outside.L_meta_65188_aux.rep⟩
