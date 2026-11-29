import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64820_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 9]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [15, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327782 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64820_aux

theorem PEqualNP.Outside.L_meta_64820 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327782 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64820_aux.C, PEqualNP.Outside.L_meta_64820_aux.fan, PEqualNP.Outside.L_meta_64820_aux.back, by decide, PEqualNP.Outside.L_meta_64820_aux.rep⟩
