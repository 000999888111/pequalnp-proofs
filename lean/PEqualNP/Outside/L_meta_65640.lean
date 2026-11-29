import PEqualNP.Defs

-- L-meta-65640: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65640_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_65640_aux

theorem PEqualNP.Outside.L_meta_65640 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 17 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361575 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65640_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65640_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
