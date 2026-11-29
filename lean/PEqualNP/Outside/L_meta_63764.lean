import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63764_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [10, 17]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [14, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16230695 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63764_aux

theorem PEqualNP.Outside.L_meta_63764 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16230695 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63764_aux.C, PEqualNP.Outside.L_meta_63764_aux.fan, PEqualNP.Outside.L_meta_63764_aux.back, by decide, PEqualNP.Outside.L_meta_63764_aux.rep⟩
