import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120012_aux
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 9]⟩,
      ⟨GateOp.or, [2, 10]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [7, 4]⟩,
      ⟨GateOp.or, [10, 13]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.and, [15, 12]⟩,
      ⟨GateOp.or, [16, 5]⟩,
      ⟨GateOp.and, [11, 13]⟩,
      ⟨GateOp.or, [17, 18]⟩], 19⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.L_meta_120012_aux

open PEqualNP.Outside.L_meta_120012_aux in
theorem PEqualNP.Outside.L_meta_120012 : (
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193571 (5 * i.val + j.val)) C
    ) := ⟨wit, legal, earlier, by decide, by decide +kernel⟩
