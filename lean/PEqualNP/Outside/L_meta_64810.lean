import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64810_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 20]⟩, ⟨.and, [16, 21]⟩, ⟨.or, [19, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327777 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64810_aux

theorem PEqualNP.Outside.L_meta_64810 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327777 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64810_aux.C, PEqualNP.Outside.L_meta_64810_aux.fan, PEqualNP.Outside.L_meta_64810_aux.back, by decide, PEqualNP.Outside.L_meta_64810_aux.rep⟩
