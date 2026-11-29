import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64512_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [17, 19]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [11, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291809 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64512_aux

theorem PEqualNP.Outside.L_meta_64512 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291809 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64512_aux.C, PEqualNP.Outside.L_meta_64512_aux.fan, PEqualNP.Outside.L_meta_64512_aux.back, by decide, PEqualNP.Outside.L_meta_64512_aux.rep⟩
