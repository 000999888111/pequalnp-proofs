import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64600_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [4, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [13, 18]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295079 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64600_aux

theorem PEqualNP.Outside.L_meta_64600 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295079 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64600_aux.C, PEqualNP.Outside.L_meta_64600_aux.fan, PEqualNP.Outside.L_meta_64600_aux.back, by decide, PEqualNP.Outside.L_meta_64600_aux.rep⟩
