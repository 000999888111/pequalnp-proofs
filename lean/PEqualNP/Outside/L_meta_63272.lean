import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63272_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999302 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63272_aux

theorem PEqualNP.Outside.L_meta_63272 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999302 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63272_aux.C, PEqualNP.Outside.L_meta_63272_aux.fan, PEqualNP.Outside.L_meta_63272_aux.back, by decide, PEqualNP.Outside.L_meta_63272_aux.rep⟩
