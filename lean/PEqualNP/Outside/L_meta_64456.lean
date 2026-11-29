import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64456_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [5, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [17, 20]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18263270 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64456_aux

theorem PEqualNP.Outside.L_meta_64456 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18263270 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64456_aux.C, PEqualNP.Outside.L_meta_64456_aux.fan, PEqualNP.Outside.L_meta_64456_aux.back, by decide, PEqualNP.Outside.L_meta_64456_aux.rep⟩
