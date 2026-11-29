import PEqualNP.Defs

-- L-meta-65044: a monotone circuit of 11 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65044_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [14, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_65044_aux

theorem PEqualNP.Outside.L_meta_65044 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397377 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65044_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65044_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
