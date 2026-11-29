import PEqualNP.Defs

-- L-meta-65596: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65596_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [10, 20]⟩, ⟨GateOp.or, [12, 21]⟩, ⟨GateOp.or, [19, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_65596_aux

theorem PEqualNP.Outside.L_meta_65596 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361347 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65596_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65596_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
