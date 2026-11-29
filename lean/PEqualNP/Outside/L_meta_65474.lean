import PEqualNP.Defs

-- L-meta-65474: a monotone circuit of 9 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65474_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [5, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_65474_aux

theorem PEqualNP.Outside.L_meta_65474 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356129 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65474_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65474_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
