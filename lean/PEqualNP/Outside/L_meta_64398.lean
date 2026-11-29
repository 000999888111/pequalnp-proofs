import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64398_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [4, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [15, 18]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [17, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18194662 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64398_aux

theorem PEqualNP.Outside.L_meta_64398 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18194662 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64398_aux.C, PEqualNP.Outside.L_meta_64398_aux.fan, PEqualNP.Outside.L_meta_64398_aux.back, by decide, PEqualNP.Outside.L_meta_64398_aux.rep⟩
