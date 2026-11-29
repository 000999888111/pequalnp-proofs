import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76040

def C76040 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_76040

open PEqualNP.Outside.L_meta_76040

theorem PEqualNP.Outside.L_meta_76040 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7025194424 (6 * i.val + j.val)) C)
:= by
  refine ⟨C76040, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C76040, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    rcases hg with rfl | hg
    · exact ⟨by simp [Set.mem_insert_iff], by decide⟩
    exact absurd hg (by simp)
  · decide
  · decide
  · decide
