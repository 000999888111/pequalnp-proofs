import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63008

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 12 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768994 (5 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_63008

theorem PEqualNP.Outside.L_meta_63008 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768994 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63008.cm, PEqualNP.Outside.L_meta_63008.cm_cls, PEqualNP.Outside.L_meta_63008.cm_reads, PEqualNP.Outside.L_meta_63008.cm_size, PEqualNP.Outside.L_meta_63008.cm_rep⟩
