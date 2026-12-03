import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135907

-- For inputs a,b,c,d,e,f, let p = b ∧ c and q = a ∧ e.
-- The output is ((p ∨ (f ∧ q)) ∧ ¬(p ∧ (d ∨ q))) ∨ (a ∧ d ∧ ¬e).
def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 3]⟩,
    ⟨.and, [0, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [6, 10]⟩,
    ⟨.not, [11]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 13]⟩,
    ⟨.and, [12, 14]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135907

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135907 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (3056443038738983616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  refine ⟨PEqualNP.Outside.L_meta_135907.witness, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.Outside.L_meta_135907.witness, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide
  · decide +kernel
