import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66926

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
  ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.or, [14, 0]⟩,
  ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [2, 5]⟩,
  ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [21, 7]⟩, ⟨GateOp.and, [12, 9]⟩,
  ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [24, 22]⟩, ⟨GateOp.or, [25, 23]⟩], 26⟩

theorem witness_mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

theorem witness_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  intro j hj i hi
  have hj15 : j < 15 := by simpa [witness] using hj
  interval_cases j <;> simp [witness, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi ⊢ <;> omega

theorem witness_right : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66245966118 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_66926

theorem PEqualNP.Outside.L_meta_66926 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66245966118 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66926.witness, PEqualNP.Outside.L_meta_66926.witness_mono,
    PEqualNP.Outside.L_meta_66926.witness_reads, by decide, PEqualNP.Outside.L_meta_66926.witness_right⟩
