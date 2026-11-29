import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65300_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [16, 18]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [11, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447206 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_65300_aux

theorem PEqualNP.Outside.L_meta_65300 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447206 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65300_aux.C, PEqualNP.Outside.L_meta_65300_aux.fan, PEqualNP.Outside.L_meta_65300_aux.back, by decide, PEqualNP.Outside.L_meta_65300_aux.rep⟩
