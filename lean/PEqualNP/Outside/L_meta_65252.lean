import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65252_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [14, 20]⟩, ⟨.or, [7, 17]⟩, ⟨.and, [13, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446183 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65252_aux

theorem PEqualNP.Outside.L_meta_65252 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446183 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65252_aux.C, PEqualNP.Outside.L_meta_65252_aux.fan, PEqualNP.Outside.L_meta_65252_aux.back, by decide, PEqualNP.Outside.L_meta_65252_aux.rep⟩
