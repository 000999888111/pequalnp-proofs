import Mathlib
import PEqualNP.Defs

/-!
# Side-five table 20561315 in 10 AND/OR/NOT gates
A fan-in-two AND/OR/NOT circuit of 10 gates, reading only earlier wires, that is right on
every one-row-one-column input for the 5×5 table with bit `5 * i + j` of `20561315`.
Columns are grouped by their row sets. Column 0 takes every row (no AND), column 1 takes
every row except row 1 (one NOT on `x1`), columns 2 and 3 take rows 1 and 2, and
column 4 takes rows 3 and 4.
-/

theorem PEqualNP.Outside.L_meta_71938 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561315 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
