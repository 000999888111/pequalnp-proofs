import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64438_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [0, 16]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [13, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18230499 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64438_aux

theorem PEqualNP.Outside.L_meta_64438 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18230499 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64438_aux.C, PEqualNP.Outside.L_meta_64438_aux.fan, PEqualNP.Outside.L_meta_64438_aux.back, by decide, PEqualNP.Outside.L_meta_64438_aux.rep⟩
