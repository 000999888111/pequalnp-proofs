import PEqualNP.Defs

-- L-meta-75198: a monotone circuit of 7 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_75198_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_75198_aux

theorem PEqualNP.Outside.L_meta_75198 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 7 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33143907 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75198_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_75198_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
