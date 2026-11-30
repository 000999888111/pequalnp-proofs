import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66804

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
  ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [4, 14]⟩,
  ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [18, 10]⟩,
  ⟨GateOp.and, [1, 19]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [2, 21]⟩, ⟨GateOp.or, [6, 8]⟩,
  ⟨GateOp.and, [5, 23]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [25, 17]⟩, ⟨GateOp.or, [26, 20]⟩,
  ⟨GateOp.or, [27, 22]⟩, ⟨GateOp.or, [28, 24]⟩], 29⟩

theorem witness_mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

theorem witness_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  intro j hj i hi
  have hj18 : j < 18 := by simpa [witness] using hj
  interval_cases j <;> simp [witness, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi ⊢ <;> omega

theorem witness_right : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5739452190 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_66804

theorem PEqualNP.Outside.L_meta_66804 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5739452190 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66804.witness, PEqualNP.Outside.L_meta_66804.witness_mono,
    PEqualNP.Outside.L_meta_66804.witness_reads, by decide, PEqualNP.Outside.L_meta_66804.witness_right⟩
