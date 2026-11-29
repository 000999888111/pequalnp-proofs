import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63194_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950691 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63194_aux

theorem PEqualNP.Outside.L_meta_63194 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950691 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63194_aux.C, PEqualNP.Outside.L_meta_63194_aux.fan, PEqualNP.Outside.L_meta_63194_aux.back, by decide, PEqualNP.Outside.L_meta_63194_aux.rep⟩
