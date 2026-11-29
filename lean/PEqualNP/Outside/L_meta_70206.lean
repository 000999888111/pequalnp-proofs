import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70206_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem C_kind : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem C_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem C_size : C.size ≤ 10 := by decide

theorem C_rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771045 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_70206_aux

theorem PEqualNP.Outside.L_meta_70206 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771045 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70206_aux.C, PEqualNP.Outside.L_meta_70206_aux.C_kind, PEqualNP.Outside.L_meta_70206_aux.C_reads, PEqualNP.Outside.L_meta_70206_aux.C_size, PEqualNP.Outside.L_meta_70206_aux.C_rep⟩
