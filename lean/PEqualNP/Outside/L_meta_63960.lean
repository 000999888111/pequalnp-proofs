import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63960_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17145029 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63960_aux

theorem PEqualNP.Outside.L_meta_63960 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17145029 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63960_aux.C, PEqualNP.Outside.L_meta_63960_aux.fan, PEqualNP.Outside.L_meta_63960_aux.back, by decide, PEqualNP.Outside.L_meta_63960_aux.rep⟩
