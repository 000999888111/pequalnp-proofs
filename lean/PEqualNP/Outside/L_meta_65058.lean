import PEqualNP.Defs

-- L-meta-65058: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65058_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [12, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_65058_aux

theorem PEqualNP.Outside.L_meta_65058 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397414 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65058_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65058_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
