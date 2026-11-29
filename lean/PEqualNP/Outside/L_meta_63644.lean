import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63644_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [14, 19]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [17, 22]⟩], 23⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16098534 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63644_aux

theorem PEqualNP.Outside.L_meta_63644 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16098534 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63644_aux.C, PEqualNP.Outside.L_meta_63644_aux.fan, PEqualNP.Outside.L_meta_63644_aux.back, by decide, PEqualNP.Outside.L_meta_63644_aux.rep⟩
