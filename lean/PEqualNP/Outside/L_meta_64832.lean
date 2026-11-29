import PEqualNP.Defs

-- L-meta-64832: a monotone circuit of 16 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64832_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.and, [19, 21]⟩, ⟨GateOp.or, [2, 22]⟩, ⟨GateOp.and, [18, 23]⟩, ⟨GateOp.or, [20, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_64832_aux

theorem PEqualNP.Outside.L_meta_64832 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 16 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18328802 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64832_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64832_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
