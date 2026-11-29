import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65762_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [4, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [6, 16]⟩, ⟨.and, [17, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395233 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65762_aux

theorem PEqualNP.Outside.L_meta_65762 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395233 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65762_aux.C, PEqualNP.Outside.L_meta_65762_aux.fan, PEqualNP.Outside.L_meta_65762_aux.back, by decide, PEqualNP.Outside.L_meta_65762_aux.rep⟩
