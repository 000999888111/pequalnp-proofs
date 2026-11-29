import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64618_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [16, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18297159 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64618_aux

theorem PEqualNP.Outside.L_meta_64618 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18297159 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64618_aux.C, PEqualNP.Outside.L_meta_64618_aux.fan, PEqualNP.Outside.L_meta_64618_aux.back, by decide, PEqualNP.Outside.L_meta_64618_aux.rep⟩
