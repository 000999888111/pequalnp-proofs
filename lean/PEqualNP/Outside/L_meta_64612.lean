import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64612_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [22, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18296037 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64612_aux

theorem PEqualNP.Outside.L_meta_64612 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18296037 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64612_aux.C, PEqualNP.Outside.L_meta_64612_aux.fan, PEqualNP.Outside.L_meta_64612_aux.back, by decide, PEqualNP.Outside.L_meta_64612_aux.rep⟩
