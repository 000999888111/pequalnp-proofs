import PEqualNP.Defs

-- L-meta-65644: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65644_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [6, 18]⟩, ⟨GateOp.or, [1, 19]⟩, ⟨GateOp.and, [16, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_65644_aux

theorem PEqualNP.Outside.L_meta_65644 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361603 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65644_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65644_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
