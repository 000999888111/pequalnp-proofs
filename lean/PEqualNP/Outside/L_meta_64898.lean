import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64898_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [3, 22]⟩, ⟨.and, [21, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331975 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64898_aux

theorem PEqualNP.Outside.L_meta_64898 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331975 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64898_aux.C, PEqualNP.Outside.L_meta_64898_aux.fan, PEqualNP.Outside.L_meta_64898_aux.back, by decide, PEqualNP.Outside.L_meta_64898_aux.rep⟩
