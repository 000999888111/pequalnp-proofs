import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74125 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983783 (5 * i.val + j.val)) C) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [8, 9]⟩,
      ⟨.and, [4, 10]⟩,
      ⟨.and, [3, 9]⟩,
      ⟨.or, [1, 2]⟩,
      ⟨.or, [6, 8]⟩,
      ⟨.and, [13, 14]⟩,
      ⟨.or, [0, 2]⟩,
      ⟨.or, [16, 3]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.and, [17, 18]⟩,
      ⟨.or, [11, 12]⟩,
      ⟨.or, [20, 15]⟩,
      ⟨.or, [21, 19]⟩,
      ⟨.or, [22, 5]⟩], 23⟩
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit, Set.mem_insert_iff]
  · intro gate bound wire member
    have gateBound : gate < 14 := by simpa [circuit] using bound
    interval_cases gate <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, circuit] at member <;> omega
