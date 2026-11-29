import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65750_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [7, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [3, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [14, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395169 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65750_aux

theorem PEqualNP.Outside.L_meta_65750 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395169 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65750_aux.C, PEqualNP.Outside.L_meta_65750_aux.fan, PEqualNP.Outside.L_meta_65750_aux.back, by decide, PEqualNP.Outside.L_meta_65750_aux.rep⟩
