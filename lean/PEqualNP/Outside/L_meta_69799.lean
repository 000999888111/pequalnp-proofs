import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69799
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : List Gate := [⟨.or, [3, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [14, 15]⟩]

theorem c1 : FanInTwo ⟨W, 16⟩ := by simp [FanInTwo, W]
theorem c0 : NestedCover.ReadsBack 10 ⟨W, 16⟩ := by
  unfold NestedCover.ReadsBack
  decide +kernel
theorem c2 : (⟨W, 16⟩ : Circuit).size ≤ 7 := by decide
theorem c3 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7507043 (5 * i.val + j.val)) ⟨W, 16⟩ := by decide +kernel

end PEqualNP.Outside.L_meta_69799

open PEqualNP.Outside.L_meta_69799 in
theorem PEqualNP.Outside.L_meta_69799 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7507043 (5 * i.val + j.val)) C :=
  ⟨⟨W, 16⟩, c1, c0, c2, c3⟩
