import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73227 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662633 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0,6]⟩, ⟨.or, [2,3]⟩, ⟨.or, [11,8]⟩, ⟨.or, [1,9]⟩, ⟨.or, [1,12]⟩, ⟨.and, [10,14]⟩, ⟨.or, [15,5]⟩, ⟨.or, [7,12]⟩, ⟨.or, [7,13]⟩, ⟨.and, [17,13]⟩, ⟨.or, [19,16]⟩, ⟨.and, [18,4]⟩, ⟨.or, [20,21]⟩], 22⟩
  refine ⟨C, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [C, PEqualNP.MetaComplexity.Monotone2]
