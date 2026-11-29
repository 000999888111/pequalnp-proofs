import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64408_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [7, 16]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [19, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18196710 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64408_aux

theorem PEqualNP.Outside.L_meta_64408 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18196710 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64408_aux.C, PEqualNP.Outside.L_meta_64408_aux.fan, PEqualNP.Outside.L_meta_64408_aux.back, by decide, PEqualNP.Outside.L_meta_64408_aux.rep⟩
