import Mathlib
import PEqualNP.Defs

/-!
# Side-six table 14630389603 in 17 AND/OR gates
A monotone fan-in-two AND/OR circuit of 17 gates, reading only earlier wires, that is right on
every one-row-one-column input for the 6×6 table with bit `6 * i + j` of `14630389603`.
Rows are grouped by their column sets; the column OR `y0 ∨ y2 ∨ y3` is shared between
rows 1 and 5.
-/

theorem PEqualNP.Outside.L_meta_68330 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14630389603 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [0, 16]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [4, 17]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [27, 26]⟩], 28⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
