import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70456_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem C_kind : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem C_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem C_size : C.size ≤ 12 := by decide

theorem C_rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16031975 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_70456_aux

theorem PEqualNP.Outside.L_meta_70456 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16031975 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70456_aux.C, PEqualNP.Outside.L_meta_70456_aux.C_kind, PEqualNP.Outside.L_meta_70456_aux.C_reads, PEqualNP.Outside.L_meta_70456_aux.C_size, PEqualNP.Outside.L_meta_70456_aux.C_rep⟩
