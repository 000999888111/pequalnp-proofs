import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65298_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [12, 19]⟩, ⟨.or, [4, 18]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [17, 22]⟩, ⟨.or, [16, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447205 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65298_aux

theorem PEqualNP.Outside.L_meta_65298 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447205 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65298_aux.C, PEqualNP.Outside.L_meta_65298_aux.fan, PEqualNP.Outside.L_meta_65298_aux.back, by decide, PEqualNP.Outside.L_meta_65298_aux.rep⟩
