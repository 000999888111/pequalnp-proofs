import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

theorem PEqualNP.Outside.L_meta_135888 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 11 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (9277274768693444352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩, ?_, by decide, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
