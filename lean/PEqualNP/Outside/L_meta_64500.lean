import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64500_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [4, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [13, 19]⟩, ⟨.or, [14, 18]⟩, ⟨.and, [20, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18290851 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64500_aux

theorem PEqualNP.Outside.L_meta_64500 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18290851 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64500_aux.C, PEqualNP.Outside.L_meta_64500_aux.fan, PEqualNP.Outside.L_meta_64500_aux.back, by decide, PEqualNP.Outside.L_meta_64500_aux.rep⟩
