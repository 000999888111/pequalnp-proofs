import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65278_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [2, 18]⟩, ⟨.and, [15, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447012 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65278_aux

theorem PEqualNP.Outside.L_meta_65278 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447012 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65278_aux.C, PEqualNP.Outside.L_meta_65278_aux.fan, PEqualNP.Outside.L_meta_65278_aux.back, by decide, PEqualNP.Outside.L_meta_65278_aux.rep⟩
