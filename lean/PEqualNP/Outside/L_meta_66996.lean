import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66996

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover

def C : Circuit := ⟨[
  ⟨.or, [6, 8]⟩, ⟨.and, [0, 12]⟩,
  ⟨.or, [7, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [1, 17]⟩,
  ⟨.or, [12, 10]⟩, ⟨.and, [2, 19]⟩,
  ⟨.and, [3, 10]⟩,
  ⟨.or, [6, 7]⟩, ⟨.or, [22, 9]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [4, 24]⟩,
  ⟨.and, [5, 14]⟩,
  ⟨.or, [13, 18]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩
], 31⟩

def A : Fin 6 → Fin 6 → Bool := fun i j => Nat.testBit 6899720069 (6 * i.val + j.val)

theorem mono : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [Set.mem_insert_iff, Set.mem_singleton_iff]

set_option maxHeartbeats 0 in
theorem rb : ReadsBack 12 C := by decide +kernel

set_option maxHeartbeats 0 in
theorem sz : C.size ≤ 21 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rep : Represents A C := by decide +kernel

end PEqualNP.Outside.L_meta_66996

open PEqualNP.Outside.L_meta_66996 in
theorem PEqualNP.Outside.L_meta_66996 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6899720069 (6 * i.val + j.val)) C) := by
  exact ⟨C, mono, rb, sz, rep⟩
