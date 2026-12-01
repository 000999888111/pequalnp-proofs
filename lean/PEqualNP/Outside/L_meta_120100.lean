import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120100_aux
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [7, 8]⟩,
      ⟨GateOp.or, [5, 11]⟩,
      ⟨GateOp.and, [0, 12]⟩,
      ⟨GateOp.or, [13, 10]⟩,
      ⟨GateOp.or, [6, 11]⟩,
      ⟨GateOp.and, [15, 14]⟩,
      ⟨GateOp.not, [16]⟩,
      ⟨GateOp.or, [15, 14]⟩,
      ⟨GateOp.and, [17, 18]⟩], 19⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.L_meta_120100_aux

open PEqualNP.Outside.L_meta_120100_aux in
theorem PEqualNP.Outside.L_meta_120100 : (
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397635 (5 * i.val + j.val)) C
    ) := ⟨wit, legal, earlier, by decide, by decide +kernel⟩
