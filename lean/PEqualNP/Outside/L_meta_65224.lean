import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65224_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [5, 17]⟩, ⟨.and, [12, 18]⟩, ⟨.or, [14, 20]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444965 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65224_aux

theorem PEqualNP.Outside.L_meta_65224 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444965 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65224_aux.C, PEqualNP.Outside.L_meta_65224_aux.fan, PEqualNP.Outside.L_meta_65224_aux.back, by decide, PEqualNP.Outside.L_meta_65224_aux.rep⟩
