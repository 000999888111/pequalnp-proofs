import PEqualNP.Defs

-- L-meta-74885: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_74885_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [20, 10]⟩, ⟨GateOp.and, [4, 21]⟩, ⟨GateOp.or, [19, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74885_aux

theorem PEqualNP.Outside.L_meta_74885 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080801 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74885_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_74885_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
