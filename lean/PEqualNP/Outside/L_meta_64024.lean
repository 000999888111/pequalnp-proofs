import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64024_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 19]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [18, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17278179 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64024_aux

theorem PEqualNP.Outside.L_meta_64024 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17278179 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64024_aux.C, PEqualNP.Outside.L_meta_64024_aux.fan, PEqualNP.Outside.L_meta_64024_aux.back, by decide, PEqualNP.Outside.L_meta_64024_aux.rep⟩
