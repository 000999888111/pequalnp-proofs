import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65578_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [4, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [2, 20]⟩, ⟨.or, [17, 21]⟩, ⟨.and, [18, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359463 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65578_aux

theorem PEqualNP.Outside.L_meta_65578 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359463 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65578_aux.C, PEqualNP.Outside.L_meta_65578_aux.fan, PEqualNP.Outside.L_meta_65578_aux.back, by decide, PEqualNP.Outside.L_meta_65578_aux.rep⟩
