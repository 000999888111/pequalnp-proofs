import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73403

open PEqualNP.CircuitLowerBounds

def cex : Circuit := ⟨[⟨.not, [9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 4]⟩,
  ⟨.and, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [5, 18]⟩], 19⟩

theorem witness : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689961 (5 * i.val + j.val)) C := by
  refine ⟨cex, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [cex, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have hj' : j < 10 := by simpa [cex] using hj
    interval_cases j <;> simp [cex, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi ⊢ <;> omega

end PEqualNP.Outside.L_meta_73403

theorem PEqualNP.Outside.L_meta_73403 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689961 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_73403.witness
