import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75029_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.and, [13, 18]⟩], 19⟩

theorem C_kind : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem C_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem C_size : C.size ≤ 10 := by decide

theorem C_rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808163 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_75029_aux

theorem PEqualNP.Outside.L_meta_75029 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808163 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75029_aux.C, PEqualNP.Outside.L_meta_75029_aux.C_kind, PEqualNP.Outside.L_meta_75029_aux.C_reads, PEqualNP.Outside.L_meta_75029_aux.C_size, PEqualNP.Outside.L_meta_75029_aux.C_rep⟩
