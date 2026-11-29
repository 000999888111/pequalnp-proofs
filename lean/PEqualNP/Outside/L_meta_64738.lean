import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64738_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [12, 17]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [14, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324611 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64738_aux

theorem PEqualNP.Outside.L_meta_64738 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324611 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64738_aux.C, PEqualNP.Outside.L_meta_64738_aux.fan, PEqualNP.Outside.L_meta_64738_aux.back, by decide, PEqualNP.Outside.L_meta_64738_aux.rep⟩
