import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64272_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [14, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160837 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64272_aux

theorem PEqualNP.Outside.L_meta_64272 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160837 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64272_aux.C, PEqualNP.Outside.L_meta_64272_aux.fan, PEqualNP.Outside.L_meta_64272_aux.back, by decide, PEqualNP.Outside.L_meta_64272_aux.rep⟩
