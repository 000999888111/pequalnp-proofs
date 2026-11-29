import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63652_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [1, 18]⟩, ⟨.and, [11, 21]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [22, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133345 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63652_aux

theorem PEqualNP.Outside.L_meta_63652 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133345 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63652_aux.C, PEqualNP.Outside.L_meta_63652_aux.fan, PEqualNP.Outside.L_meta_63652_aux.back, by decide, PEqualNP.Outside.L_meta_63652_aux.rep⟩
