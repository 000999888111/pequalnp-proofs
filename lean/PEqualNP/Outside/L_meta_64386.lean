import PEqualNP.Defs

-- L-meta-64386: a monotone circuit of 11 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64386_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_64386_aux

theorem PEqualNP.Outside.L_meta_64386 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193635 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64386_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64386_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
