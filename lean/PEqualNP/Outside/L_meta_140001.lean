import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140001

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [4, 3]⟩,
      ⟨.or, [3, 2]⟩,
      ⟨.and, [1, 7]⟩,
      ⟨.or, [8, 6]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_140001

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_140001 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428954804496682176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140001.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140001.witness]
  · decide +kernel
