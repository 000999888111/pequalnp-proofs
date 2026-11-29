import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64356_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193539 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64356_aux

theorem PEqualNP.Outside.L_meta_64356 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193539 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64356_aux.C, PEqualNP.Outside.L_meta_64356_aux.fan, PEqualNP.Outside.L_meta_64356_aux.back, by decide, PEqualNP.Outside.L_meta_64356_aux.rep⟩
