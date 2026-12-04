import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_lib_16359 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1143717269609269384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
