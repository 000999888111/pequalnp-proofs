import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_135796

private def rowCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    -- Column disjunctions, with wires 12 through 18.
    ⟨.or, [6, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 10]⟩,
    ⟨.or, [12, 14]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [17, 6]⟩,
    -- Restrict the column tests to the six respective rows, in order.
    ⟨.and, [0, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 15]⟩,
    ⟨.and, [3, 16]⟩, ⟨.and, [4, 18]⟩, ⟨.and, [5, 17]⟩,
    ⟨.or, [19, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 24]⟩,
    ⟨.or, [25, 26]⟩, ⟨.or, [28, 27]⟩], 29⟩

private theorem rowCircuitMonotone : PEqualNP.MetaComplexity.Monotone2 rowCircuit := by
  simp [PEqualNP.MetaComplexity.Monotone2, rowCircuit]

-- The finite decision proof follows the pattern in L_meta_130731.lean at
-- 0a2d520935287782ccf347cb8aaad4869fbb8c0e, using the new monotone circuit.
private theorem rowCircuitReads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 rowCircuit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

private theorem rowCircuitRepresents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13111227907 (6 * i.val + j.val)) rowCircuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_135796

theorem PEqualNP.Outside.L_meta_135796 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13111227907 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_135796.rowCircuit, PEqualNP.Outside.L_meta_135796.rowCircuitMonotone,
   PEqualNP.Outside.L_meta_135796.rowCircuitReads, by decide,
   PEqualNP.Outside.L_meta_135796.rowCircuitRepresents⟩
