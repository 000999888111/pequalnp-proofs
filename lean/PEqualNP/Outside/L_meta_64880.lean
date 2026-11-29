import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64880_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [20, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331874 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64880_aux

theorem PEqualNP.Outside.L_meta_64880 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331874 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64880_aux.C, PEqualNP.Outside.L_meta_64880_aux.fan, PEqualNP.Outside.L_meta_64880_aux.back, by decide, PEqualNP.Outside.L_meta_64880_aux.rep⟩
