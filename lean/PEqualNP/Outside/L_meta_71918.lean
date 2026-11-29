import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_71918_aux

def sideFiveCircuit71918 : Circuit :=
  { gates := [
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [17, 14]⟩,
    ⟨.or, [18, 15]⟩,
    ⟨.or, [19, 16]⟩],
    output := 20 }

end PEqualNP.Outside.L_meta_71918_aux

theorem PEqualNP.Outside.L_meta_71918 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561121 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_71918_aux.sideFiveCircuit71918, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_71918_aux.sideFiveCircuit71918]
  · intro j hj i hi
    change j < 11 at hj
    interval_cases j <;>
      simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt, PEqualNP.Outside.L_meta_71918_aux.sideFiveCircuit71918] <;> omega
  · decide
  · intro u v
    fin_cases u <;> fin_cases v <;> decide
