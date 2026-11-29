import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65250_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [12, 20]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [21, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446181 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65250_aux

theorem PEqualNP.Outside.L_meta_65250 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446181 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65250_aux.C, PEqualNP.Outside.L_meta_65250_aux.fan, PEqualNP.Outside.L_meta_65250_aux.back, by decide, PEqualNP.Outside.L_meta_65250_aux.rep⟩
