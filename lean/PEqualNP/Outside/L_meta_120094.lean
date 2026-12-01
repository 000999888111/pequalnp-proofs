import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120094_aux
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [10, 6]⟩,
      ⟨GateOp.or, [12, 2]⟩,
      ⟨GateOp.and, [9, 11]⟩,
      ⟨GateOp.or, [5, 14]⟩,
      ⟨GateOp.and, [13, 15]⟩,
      ⟨GateOp.not, [16]⟩,
      ⟨GateOp.or, [13, 15]⟩,
      ⟨GateOp.and, [18, 17]⟩], 19⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.L_meta_120094_aux

open PEqualNP.Outside.L_meta_120094_aux in
theorem PEqualNP.Outside.L_meta_120094 : (
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397283 (5 * i.val + j.val)) C
    ) := ⟨wit, legal, earlier, by decide, by decide +kernel⟩
