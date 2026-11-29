import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64488_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem C_mono : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem C_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem C_size : C.size ≤ 10 := by decide

theorem C_rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18290721 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64488_aux

theorem PEqualNP.Outside.L_meta_64488 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18290721 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64488_aux.C, PEqualNP.Outside.L_meta_64488_aux.C_mono, PEqualNP.Outside.L_meta_64488_aux.C_reads, PEqualNP.Outside.L_meta_64488_aux.C_size, PEqualNP.Outside.L_meta_64488_aux.C_rep⟩
