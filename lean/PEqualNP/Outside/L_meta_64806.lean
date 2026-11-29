import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64806_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327749 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64806_aux

theorem PEqualNP.Outside.L_meta_64806 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327749 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64806_aux.C, PEqualNP.Outside.L_meta_64806_aux.fan, PEqualNP.Outside.L_meta_64806_aux.back, by decide, PEqualNP.Outside.L_meta_64806_aux.rep⟩
