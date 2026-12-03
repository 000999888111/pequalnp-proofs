import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135904

-- Witness from lean/PEqualNP/Outside/V_meta_128250__k12.lean at
-- b162dcc260876704c2faf55372824d167443118a, with explicit readback and NOT bounds below.
def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [4, 0]⟩,
    ⟨.or, [3, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 9]⟩,
    ⟨.and, [3, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 1]⟩,
    ⟨.or, [13, 12]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_135904

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135904 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18101078730556219950 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  refine ⟨PEqualNP.Outside.L_meta_135904.witness, PEqualNP.Outside.L_meta_135904.basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide
  · decide +kernel
