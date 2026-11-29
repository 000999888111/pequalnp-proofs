import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64900_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [2, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [14, 17]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [4, 19]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [20, 21]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [22, 24]⟩, ⟨.or, [23, 25]⟩, ⟨.or, [18, 26]⟩], 27⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332007 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64900_aux

theorem PEqualNP.Outside.L_meta_64900 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332007 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64900_aux.C, PEqualNP.Outside.L_meta_64900_aux.fan, PEqualNP.Outside.L_meta_64900_aux.back, by decide, PEqualNP.Outside.L_meta_64900_aux.rep⟩
