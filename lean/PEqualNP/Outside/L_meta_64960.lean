import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64960_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [11, 17]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332999 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64960_aux

theorem PEqualNP.Outside.L_meta_64960 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332999 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64960_aux.C, PEqualNP.Outside.L_meta_64960_aux.fan, PEqualNP.Outside.L_meta_64960_aux.back, by decide, PEqualNP.Outside.L_meta_64960_aux.rep⟩
