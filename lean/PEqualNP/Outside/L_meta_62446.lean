import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62446_aux
open PEqualNP.CircuitLowerBounds

def circ : Circuit where
  gates := [
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.and, [8, 15]⟩,
    ⟨GateOp.and, [12, 16]⟩,
    ⟨GateOp.or, [18, 17]⟩]
  output := 19

end PEqualNP.Outside.L_meta_62446_aux

theorem PEqualNP.Outside.L_meta_62446 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8657059 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_62446_aux.circ, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_62446_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    simp only [PEqualNP.Outside.L_meta_62446_aux.circ, List.length] at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt, PEqualNP.Outside.L_meta_62446_aux.circ] <;> omega
  · decide
  · unfold PEqualNP.Represents.Represents
    decide
