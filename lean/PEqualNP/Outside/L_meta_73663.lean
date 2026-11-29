import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73663 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873899 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5,6]⟩, ⟨.or, [7,10]⟩, ⟨.and, [4,11]⟩, ⟨.or, [6,8]⟩, ⟨.and, [3,13]⟩, ⟨.or, [7,8]⟩, ⟨.and, [2,15]⟩, ⟨.and, [1,9]⟩, ⟨.or, [7,9]⟩, ⟨.and, [0,18]⟩, ⟨.or, [12,14]⟩, ⟨.or, [16,20]⟩, ⟨.or, [17,21]⟩, ⟨.or, [19,22]⟩, ⟨.not, [23]⟩], 24⟩
  refine ⟨C, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [C, PEqualNP.MetaComplexity.FanInTwo]
