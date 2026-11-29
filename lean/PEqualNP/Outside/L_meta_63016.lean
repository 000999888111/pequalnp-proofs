import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63016

def circ : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 20] }], output := 21 }

theorem circ_mono : PEqualNP.MetaComplexity.Monotone2 circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem circ_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by
  decide

theorem circ_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770016 (5 * i.val + j.val)) circ := by
  decide

end PEqualNP.Outside.L_meta_63016

theorem PEqualNP.Outside.L_meta_63016 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770016 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63016.circ, PEqualNP.Outside.L_meta_63016.circ_mono,
    PEqualNP.Outside.L_meta_63016.circ_reads, by decide, PEqualNP.Outside.L_meta_63016.circ_rep⟩
