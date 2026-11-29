import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64374_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 17]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [21, 22]⟩, ⟨.and, [20, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193603 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64374_aux

theorem PEqualNP.Outside.L_meta_64374 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193603 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64374_aux.C, PEqualNP.Outside.L_meta_64374_aux.fan, PEqualNP.Outside.L_meta_64374_aux.back, by decide, PEqualNP.Outside.L_meta_64374_aux.rep⟩
