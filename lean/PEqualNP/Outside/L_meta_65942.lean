import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65942_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [4, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [0, 16]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [4, 19]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [15, 21]⟩, ⟨.and, [20, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426915 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65942_aux

theorem PEqualNP.Outside.L_meta_65942 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426915 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65942_aux.C, PEqualNP.Outside.L_meta_65942_aux.fan, PEqualNP.Outside.L_meta_65942_aux.back, by decide, PEqualNP.Outside.L_meta_65942_aux.rep⟩
