import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62990_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [4, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [14, 19]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [20, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768930 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_62990_aux

theorem PEqualNP.Outside.L_meta_62990 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768930 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62990_aux.C, PEqualNP.Outside.L_meta_62990_aux.fan, PEqualNP.Outside.L_meta_62990_aux.back, by decide, PEqualNP.Outside.L_meta_62990_aux.rep⟩
