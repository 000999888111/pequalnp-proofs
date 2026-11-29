import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65800_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [17, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395431 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65800_aux

theorem PEqualNP.Outside.L_meta_65800 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395431 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65800_aux.C, PEqualNP.Outside.L_meta_65800_aux.fan, PEqualNP.Outside.L_meta_65800_aux.back, by decide, PEqualNP.Outside.L_meta_65800_aux.rep⟩
