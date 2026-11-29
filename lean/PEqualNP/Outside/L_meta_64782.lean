import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64782_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [20, 21]⟩, ⟨.and, [17, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326754 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64782_aux

theorem PEqualNP.Outside.L_meta_64782 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326754 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64782_aux.C, PEqualNP.Outside.L_meta_64782_aux.fan, PEqualNP.Outside.L_meta_64782_aux.back, by decide, PEqualNP.Outside.L_meta_64782_aux.rep⟩
