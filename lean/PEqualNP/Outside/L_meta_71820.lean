import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71820 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495847 (5 * i.val + j.val)) C) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 2]⟩,
      ⟨.or, [0, 10]⟩,
      ⟨.or, [4, 11]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.and, [6, 12]⟩,
      ⟨.and, [7, 11]⟩,
      ⟨.and, [8, 10]⟩,
      ⟨.and, [9, 13]⟩,
      ⟨.or, [5, 14]⟩,
      ⟨.or, [15, 16]⟩,
      ⟨.or, [17, 18]⟩,
      ⟨.or, [19, 20]⟩], 21⟩
  refine ⟨circuit, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit, Set.mem_insert_iff]
  · intro gate bound wire member
    have gateBound : gate < 12 := by simpa [circuit] using bound
    interval_cases gate <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, circuit] at member <;> omega
  · decide +kernel
