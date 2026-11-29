import PEqualNP.Defs

-- L-meta-64956: a monotone circuit of 10 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64956_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_64956_aux

theorem PEqualNP.Outside.L_meta_64956 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 10 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332967 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64956_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64956_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
