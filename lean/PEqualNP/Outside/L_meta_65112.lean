import PEqualNP.Defs

-- L-meta-65112: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65112_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.or, [8, 18]⟩, ⟨GateOp.or, [5, 20]⟩, ⟨GateOp.and, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_65112_aux

theorem PEqualNP.Outside.L_meta_65112 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398502 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65112_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65112_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
