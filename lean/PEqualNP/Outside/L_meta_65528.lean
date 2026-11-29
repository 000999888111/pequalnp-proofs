import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65528_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [18, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358341 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65528_aux

theorem PEqualNP.Outside.L_meta_65528 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358341 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65528_aux.C, PEqualNP.Outside.L_meta_65528_aux.fan, PEqualNP.Outside.L_meta_65528_aux.back, by decide, PEqualNP.Outside.L_meta_65528_aux.rep⟩
