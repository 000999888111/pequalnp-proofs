import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135858

-- With inputs a through f, compute ((bd ∨ ef) ∧ ¬(ebd)) ∨ eac.
def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩,
    ⟨.and, [4, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [8, 10]⟩,
    ⟨.and, [0, 2]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [11, 13]⟩], 14⟩

-- Basis proof pattern from lean/PEqualNP/Outside/L_meta_135835.lean
-- at 2520a1b8b49462fe4ea289a98cdbb30c7d309f74, specialized to nine gates.
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135858

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135858 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (12970309754917276672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  refine ⟨PEqualNP.Outside.L_meta_135858.witness, PEqualNP.Outside.L_meta_135858.basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide
  · decide +kernel
