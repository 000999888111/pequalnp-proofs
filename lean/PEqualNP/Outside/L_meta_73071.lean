import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73071_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [12, 21]⟩, ⟨GateOp.or, [18, 22]⟩], 23⟩

theorem C_kind : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem C_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem C_size : C.size ≤ 14 := by decide

theorem C_rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658411 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_73071_aux

theorem PEqualNP.Outside.L_meta_73071 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658411 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73071_aux.C, PEqualNP.Outside.L_meta_73071_aux.C_kind, PEqualNP.Outside.L_meta_73071_aux.C_reads, PEqualNP.Outside.L_meta_73071_aux.C_size, PEqualNP.Outside.L_meta_73071_aux.C_rep⟩
