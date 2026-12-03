import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130757

def circuit130757 : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [1, 11]⟩,
        ⟨.or, [4, 12]⟩,
        ⟨.or, [13, 9]⟩,
        ⟨.or, [7, 3]⟩,
        ⟨.or, [2, 10]⟩,
        ⟨.or, [15, 4]⟩,
        ⟨.or, [15, 16]⟩,
        ⟨.and, [18, 14]⟩,
        ⟨.or, [5, 19]⟩,
        ⟨.or, [16, 12]⟩,
        ⟨.or, [20, 8]⟩,
        ⟨.or, [20, 3]⟩,
        ⟨.not, [23]⟩,
        ⟨.and, [24, 21]⟩,
        ⟨.and, [22, 17]⟩,
        ⟨.or, [25, 26]⟩ ]
    output := 27 }

end PEqualNP.Outside.L_meta_130757

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_130757 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3065084912 (6 * i.val + j.val)) C)) := by
  refine ⟨PEqualNP.Outside.L_meta_130757.circuit130757, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo,
      PEqualNP.Outside.L_meta_130757.circuit130757]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    intro j hj
    change j < 16 at hj
    interval_cases j <;>
      norm_num [PEqualNP.MetaComplexity.NestedCover.gateAt,
        PEqualNP.Outside.L_meta_130757.circuit130757]
  · decide
  · decide
  · decide
