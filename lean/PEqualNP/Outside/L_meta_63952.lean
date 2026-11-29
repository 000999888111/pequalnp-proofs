import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63952

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.and, [6, 19]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [6, 14]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144994 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63952

theorem PEqualNP.Outside.L_meta_63952 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144994 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63952.witness, PEqualNP.Outside.L_meta_63952.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63952.witness_represents⟩
