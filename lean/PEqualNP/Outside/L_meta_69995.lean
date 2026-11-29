import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69995

def cand : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨.and, [4, 8]⟩,
      ⟨.not, [2]⟩,
      ⟨.and, [5, 11]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.and, [13, 14]⟩,
      ⟨.or, [12, 15]⟩,
      ⟨.or, [10, 16]⟩]
    output := 17 }

end PEqualNP.Outside.L_meta_69995

theorem PEqualNP.Outside.L_meta_69995 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672737 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_69995.cand, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_69995.cand]
  · intro j hj i hi
    have hj' : j < 8 := hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, PEqualNP.Outside.L_meta_69995.cand] at hi <;> omega
