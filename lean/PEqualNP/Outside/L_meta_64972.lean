import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64972_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [0, 16]⟩, ⟨.and, [9, 17]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [14, 21]⟩, ⟨.or, [18, 22]⟩, ⟨.or, [13, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333127 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64972_aux

theorem PEqualNP.Outside.L_meta_64972 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333127 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64972_aux.C, PEqualNP.Outside.L_meta_64972_aux.fan, PEqualNP.Outside.L_meta_64972_aux.back, by decide, PEqualNP.Outside.L_meta_64972_aux.rep⟩
