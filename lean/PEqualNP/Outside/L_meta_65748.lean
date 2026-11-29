import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65748_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [19, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395139 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65748_aux

theorem PEqualNP.Outside.L_meta_65748 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395139 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65748_aux.C, PEqualNP.Outside.L_meta_65748_aux.fan, PEqualNP.Outside.L_meta_65748_aux.back, by decide, PEqualNP.Outside.L_meta_65748_aux.rep⟩
