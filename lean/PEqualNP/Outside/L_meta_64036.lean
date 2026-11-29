import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64036_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [2, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [20, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17282407 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64036_aux

theorem PEqualNP.Outside.L_meta_64036 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17282407 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64036_aux.C, PEqualNP.Outside.L_meta_64036_aux.fan, PEqualNP.Outside.L_meta_64036_aux.back, by decide, PEqualNP.Outside.L_meta_64036_aux.rep⟩
