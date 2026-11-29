import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65904_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [2, 20]⟩, ⟨.and, [19, 22]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [23, 24]⟩], 25⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423875 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65904_aux

theorem PEqualNP.Outside.L_meta_65904 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423875 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65904_aux.C, PEqualNP.Outside.L_meta_65904_aux.fan, PEqualNP.Outside.L_meta_65904_aux.back, by decide, PEqualNP.Outside.L_meta_65904_aux.rep⟩
