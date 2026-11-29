import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64614_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [11, 16]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [12, 20]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [17, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18296038 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64614_aux

theorem PEqualNP.Outside.L_meta_64614 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18296038 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64614_aux.C, PEqualNP.Outside.L_meta_64614_aux.fan, PEqualNP.Outside.L_meta_64614_aux.back, by decide, PEqualNP.Outside.L_meta_64614_aux.rep⟩
