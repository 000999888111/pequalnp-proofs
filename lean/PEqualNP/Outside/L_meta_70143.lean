import PEqualNP.Defs
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.L_meta_70143

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨.not, [4]⟩,
      ⟨.and, [5,10]⟩,
      ⟨.or, [1,4]⟩,
      ⟨.and, [6,12]⟩,
      ⟨.or, [0,1]⟩,
      ⟨.and, [7,14]⟩,
      ⟨.not, [14]⟩,
      ⟨.and, [8,16]⟩,
      ⟨.or, [11,13]⟩,
      ⟨.or, [18,15]⟩,
      ⟨.or, [19,17]⟩],
    output := 20 }

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem valid :
  PEqualNP.MetaComplexity.FanInTwo witness ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness ∧
  witness.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790117 (5 * i.val + j.val)) witness := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · intro j hj
    change j < 11 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, witness]

end PEqualNP.Outside.L_meta_70143

theorem PEqualNP.Outside.L_meta_70143 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790117 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_70143.witness, PEqualNP.Outside.L_meta_70143.valid⟩
