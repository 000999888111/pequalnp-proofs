import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80796

def C80796 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_80796

open PEqualNP.Outside.L_meta_80796

theorem PEqualNP.Outside.L_meta_80796 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64742970521 (6 * i.val + j.val)) C
:= by
  refine ⟨C80796, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C80796, List.mem_cons] at hg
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
