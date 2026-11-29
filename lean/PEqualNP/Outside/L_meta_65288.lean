import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65288_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [9, 17]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [16, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447079 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65288_aux

theorem PEqualNP.Outside.L_meta_65288 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447079 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65288_aux.C, PEqualNP.Outside.L_meta_65288_aux.fan, PEqualNP.Outside.L_meta_65288_aux.back, by decide, PEqualNP.Outside.L_meta_65288_aux.rep⟩
