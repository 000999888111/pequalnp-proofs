import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131043 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6850924324073766912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.and, [0, 2]⟩,
        ⟨.and, [1, 4]⟩,
        ⟨.or, [5, 7]⟩,
        ⟨.and, [3, 4]⟩,
        ⟨.and, [5, 6]⟩,
        ⟨.not, [7]⟩,
        ⟨.not, [10]⟩,
        ⟨.or, [6, 11]⟩,
        ⟨.and, [8, 13]⟩,
        ⟨.or, [9, 14]⟩,
        ⟨.and, [12, 15]⟩],
      output := 16 }
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay C (by decide +kernel)
