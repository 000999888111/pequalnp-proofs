import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72272
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : List Gate := [⟨.or, [5, 8]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [0, 16]⟩, ⟨.or, [7, 19]⟩, ⟨.and, [18, 14]⟩, ⟨.and, [20, 17]⟩, ⟨.or, [21, 22]⟩]

theorem c1 : FanInTwo ⟨W, 23⟩ := by simp [FanInTwo, W]
theorem c0 : NestedCover.ReadsBack 10 ⟨W, 23⟩ := by
  unfold NestedCover.ReadsBack
  decide +kernel
theorem c2 : (⟨W, 23⟩ : Circuit).size ≤ 14 := by decide
theorem c3 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658475 (5 * i.val + j.val)) ⟨W, 23⟩ := by decide +kernel

end PEqualNP.Outside.L_meta_72272

open PEqualNP.Outside.L_meta_72272 in
theorem PEqualNP.Outside.L_meta_72272 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658475 (5 * i.val + j.val)) C :=
  ⟨⟨W, 23⟩, c1, c0, c2, c3⟩
