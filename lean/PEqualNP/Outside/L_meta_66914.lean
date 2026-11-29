import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66914 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64565883278 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [7,8]⟩, ⟨.or, [6,7]⟩, ⟨.or, [10,13]⟩, ⟨.or, [9,12]⟩, ⟨.or, [9,14]⟩, ⟨.or, [8,9]⟩, ⟨.or, [10,11]⟩, ⟨.or, [17,18]⟩, ⟨.and, [0,15]⟩, ⟨.and, [1,12]⟩, ⟨.and, [2,14]⟩, ⟨.and, [3,16]⟩, ⟨.and, [4,9]⟩, ⟨.and, [5,19]⟩, ⟨.or, [20,21]⟩, ⟨.or, [22,26]⟩, ⟨.or, [23,27]⟩, ⟨.or, [24,28]⟩, ⟨.or, [25,29]⟩],30⟩
  refine ⟨C, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
