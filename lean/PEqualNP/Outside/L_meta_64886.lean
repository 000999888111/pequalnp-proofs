import PEqualNP.Defs

-- L-meta-64886: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64886_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [6, 17]⟩, ⟨GateOp.and, [8, 18]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.and, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_64886_aux

theorem PEqualNP.Outside.L_meta_64886 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331879 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64886_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64886_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
