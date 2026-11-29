import PEqualNP.Defs

-- L-meta-65492: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65492_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [0, 18]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.and, [15, 20]⟩, ⟨GateOp.or, [7, 21]⟩, ⟨GateOp.or, [4, 22]⟩, ⟨GateOp.and, [17, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_65492_aux

theorem PEqualNP.Outside.L_meta_65492 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356289 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65492_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65492_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
