import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69832_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [12, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [5, 14]⟩], 17⟩

theorem C_kind : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem C_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem C_size : C.size ≤ 8 := by decide

theorem C_rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576673 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_69832_aux

theorem PEqualNP.Outside.L_meta_69832 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576673 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69832_aux.C, PEqualNP.Outside.L_meta_69832_aux.C_kind, PEqualNP.Outside.L_meta_69832_aux.C_reads, PEqualNP.Outside.L_meta_69832_aux.C_size, PEqualNP.Outside.L_meta_69832_aux.C_rep⟩
