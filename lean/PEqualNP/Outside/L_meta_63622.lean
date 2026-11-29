import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63622_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [7, 18]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [21, 22]⟩, ⟨.and, [23, 24]⟩], 25⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096453 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63622_aux

theorem PEqualNP.Outside.L_meta_63622 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096453 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63622_aux.C, PEqualNP.Outside.L_meta_63622_aux.fan, PEqualNP.Outside.L_meta_63622_aux.back, by decide, PEqualNP.Outside.L_meta_63622_aux.rep⟩
