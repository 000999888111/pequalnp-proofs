import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64594_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [15, 19]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295014 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64594_aux

theorem PEqualNP.Outside.L_meta_64594 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295014 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64594_aux.C, PEqualNP.Outside.L_meta_64594_aux.fan, PEqualNP.Outside.L_meta_64594_aux.back, by decide, PEqualNP.Outside.L_meta_64594_aux.rep⟩
