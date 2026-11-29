import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64846_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [14, 20]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [19, 22]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [13, 24]⟩], 25⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18329927 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64846_aux

theorem PEqualNP.Outside.L_meta_64846 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18329927 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64846_aux.C, PEqualNP.Outside.L_meta_64846_aux.fan, PEqualNP.Outside.L_meta_64846_aux.back, by decide, PEqualNP.Outside.L_meta_64846_aux.rep⟩
