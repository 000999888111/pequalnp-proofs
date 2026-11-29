import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63266_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [12, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999297 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63266_aux

theorem PEqualNP.Outside.L_meta_63266 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999297 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63266_aux.C, PEqualNP.Outside.L_meta_63266_aux.fan, PEqualNP.Outside.L_meta_63266_aux.back, by decide, PEqualNP.Outside.L_meta_63266_aux.rep⟩
