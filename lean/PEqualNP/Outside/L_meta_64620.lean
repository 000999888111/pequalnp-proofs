import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64620_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18297191 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64620_aux

theorem PEqualNP.Outside.L_meta_64620 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18297191 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64620_aux.C, PEqualNP.Outside.L_meta_64620_aux.fan, PEqualNP.Outside.L_meta_64620_aux.back, by decide, PEqualNP.Outside.L_meta_64620_aux.rep⟩
