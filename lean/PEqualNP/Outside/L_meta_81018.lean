import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81018

def C81018 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_81018

open PEqualNP.Outside.L_meta_81018

theorem PEqualNP.Outside.L_meta_81018 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52126155852 (6 * i.val + j.val)) C)
:= by
  refine ⟨C81018, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C81018, List.mem_cons] at hg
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
