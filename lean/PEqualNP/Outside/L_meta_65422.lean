import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65422_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [11, 16]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [17, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20327653 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65422_aux

theorem PEqualNP.Outside.L_meta_65422 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20327653 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65422_aux.C, PEqualNP.Outside.L_meta_65422_aux.fan, PEqualNP.Outside.L_meta_65422_aux.back, by decide, PEqualNP.Outside.L_meta_65422_aux.rep⟩
