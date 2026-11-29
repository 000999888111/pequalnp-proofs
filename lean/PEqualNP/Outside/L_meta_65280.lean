import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65280_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447013 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65280_aux

theorem PEqualNP.Outside.L_meta_65280 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447013 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65280_aux.C, PEqualNP.Outside.L_meta_65280_aux.fan, PEqualNP.Outside.L_meta_65280_aux.back, by decide, PEqualNP.Outside.L_meta_65280_aux.rep⟩
