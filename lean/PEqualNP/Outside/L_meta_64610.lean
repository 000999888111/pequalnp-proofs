import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64610_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [12, 18]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [14, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18296036 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64610_aux

theorem PEqualNP.Outside.L_meta_64610 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18296036 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64610_aux.C, PEqualNP.Outside.L_meta_64610_aux.fan, PEqualNP.Outside.L_meta_64610_aux.back, by decide, PEqualNP.Outside.L_meta_64610_aux.rep⟩
