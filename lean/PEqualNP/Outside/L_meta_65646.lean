import PEqualNP.Defs

-- L-meta-65646: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65646_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_65646_aux

theorem PEqualNP.Outside.L_meta_65646 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361605 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65646_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65646_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
