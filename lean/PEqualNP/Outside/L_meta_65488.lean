import PEqualNP.Defs

-- L-meta-65488: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65488_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [14, 20]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [17, 21]⟩, ⟨GateOp.or, [22, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_65488_aux

theorem PEqualNP.Outside.L_meta_65488 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356227 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65488_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65488_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
