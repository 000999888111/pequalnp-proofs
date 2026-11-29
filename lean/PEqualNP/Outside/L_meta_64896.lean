import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64896_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 9]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [6, 18]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [15, 21]⟩, ⟨.and, [19, 22]⟩, ⟨.or, [11, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331974 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64896_aux

theorem PEqualNP.Outside.L_meta_64896 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331974 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64896_aux.C, PEqualNP.Outside.L_meta_64896_aux.fan, PEqualNP.Outside.L_meta_64896_aux.back, by decide, PEqualNP.Outside.L_meta_64896_aux.rep⟩
