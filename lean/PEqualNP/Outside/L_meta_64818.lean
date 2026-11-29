import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64818_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [16, 19]⟩, ⟨.and, [12, 20]⟩, ⟨.or, [18, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327781 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64818_aux

theorem PEqualNP.Outside.L_meta_64818 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327781 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64818_aux.C, PEqualNP.Outside.L_meta_64818_aux.fan, PEqualNP.Outside.L_meta_64818_aux.back, by decide, PEqualNP.Outside.L_meta_64818_aux.rep⟩
