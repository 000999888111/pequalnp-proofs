import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74459_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem C_kind : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem C_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem C_size : C.size ≤ 12 := by decide

theorem C_rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013031 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_74459_aux

theorem PEqualNP.Outside.L_meta_74459 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013031 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74459_aux.C, PEqualNP.Outside.L_meta_74459_aux.C_kind, PEqualNP.Outside.L_meta_74459_aux.C_reads, PEqualNP.Outside.L_meta_74459_aux.C_size, PEqualNP.Outside.L_meta_74459_aux.C_rep⟩
