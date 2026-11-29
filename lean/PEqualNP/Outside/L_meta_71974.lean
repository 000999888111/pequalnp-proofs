import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71974_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [10, 16]⟩, ⟨GateOp.or, [11, 18]⟩, ⟨GateOp.and, [17, 19]⟩], 20⟩

theorem C_kind : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem C_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem C_size : C.size ≤ 11 := by decide

theorem C_rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563427 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_71974_aux

theorem PEqualNP.Outside.L_meta_71974 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563427 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71974_aux.C, PEqualNP.Outside.L_meta_71974_aux.C_kind, PEqualNP.Outside.L_meta_71974_aux.C_reads, PEqualNP.Outside.L_meta_71974_aux.C_size, PEqualNP.Outside.L_meta_71974_aux.C_rep⟩
