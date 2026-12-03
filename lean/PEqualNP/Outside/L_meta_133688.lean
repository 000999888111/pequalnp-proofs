import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133688_aux
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [0, 8]⟩,
      ⟨GateOp.or, [10, 3]⟩,
      ⟨GateOp.or, [11, 4]⟩,
      ⟨GateOp.or, [7, 8]⟩,
      ⟨GateOp.and, [13, 12]⟩,
      ⟨GateOp.or, [14, 9]⟩,
      ⟨GateOp.and, [9, 12]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.or, [16, 17]⟩], 18⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.L_meta_133688_aux

open PEqualNP.Outside.L_meta_133688_aux in
theorem PEqualNP.Outside.L_meta_133688 : (
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561383 (5 * i.val + j.val)) C
    ) := ⟨wit, legal, earlier, by decide, by decide +kernel⟩
