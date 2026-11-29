import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70413
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : List Gate := [⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [17, 18]⟩]

theorem c1 : FanInTwo ⟨W, 19⟩ := by simp [FanInTwo, W]
theorem c0 : NestedCover.ReadsBack 10 ⟨W, 19⟩ := by
  unfold NestedCover.ReadsBack
  decide +kernel
theorem c2 : (⟨W, 19⟩ : Circuit).size ≤ 10 := by decide
theorem c3 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15999201 (5 * i.val + j.val)) ⟨W, 19⟩ := by decide +kernel

end PEqualNP.Outside.L_meta_70413

open PEqualNP.Outside.L_meta_70413 in
theorem PEqualNP.Outside.L_meta_70413 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15999201 (5 * i.val + j.val)) C :=
  ⟨⟨W, 19⟩, c1, c0, c2, c3⟩
