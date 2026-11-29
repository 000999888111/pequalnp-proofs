import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62417_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.and, [13, 16]⟩], 17⟩

theorem C_mono : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem C_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem C_size : C.size ≤ 8 := by decide

theorem C_rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8625248 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_62417_aux

theorem PEqualNP.Outside.L_meta_62417 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8625248 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62417_aux.C, PEqualNP.Outside.L_meta_62417_aux.C_mono, PEqualNP.Outside.L_meta_62417_aux.C_reads, PEqualNP.Outside.L_meta_62417_aux.C_size, PEqualNP.Outside.L_meta_62417_aux.C_rep⟩
