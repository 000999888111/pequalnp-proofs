import Mathlib
import PEqualNP.Defs

/-!
# Side-six table 4730115335 in 20 AND/OR gates
A monotone fan-in-two AND/OR circuit of 20 gates, reading only earlier wires, that is right on
every one-row-one-column input for the 6×6 table with bit `6 * i + j` of `4730115335`.
Rows are grouped by their column sets; the column ORs are shared between the groups
(`y3 ∨ y4`, `y0 ∨ y5` and their join serve rows 2, 3 and 4).
-/

theorem PEqualNP.Outside.L_meta_66950 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4730115335 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [17, 8]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [1, 19]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 20]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [29, 30]⟩], 31⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
