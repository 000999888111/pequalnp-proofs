import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63058_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [13, 17]⟩, ⟨.and, [13, 18]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771077 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63058_aux

theorem PEqualNP.Outside.L_meta_63058 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771077 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63058_aux.C, PEqualNP.Outside.L_meta_63058_aux.fan, PEqualNP.Outside.L_meta_63058_aux.back, by decide, PEqualNP.Outside.L_meta_63058_aux.rep⟩
