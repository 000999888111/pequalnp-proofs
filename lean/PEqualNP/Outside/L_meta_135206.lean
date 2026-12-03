import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135206 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17721945941964222178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.and, [0, 4]⟩,
        ⟨.or, [2, 3]⟩,
        ⟨.or, [1, 5]⟩,
        ⟨.not, [6]⟩,
        ⟨.or, [4, 8]⟩,
        ⟨.and, [2, 5]⟩,
        ⟨.or, [0, 10]⟩,
        ⟨.and, [9, 10]⟩,
        ⟨.and, [7, 13]⟩,
        ⟨.not, [8]⟩,
        ⟨.or, [11, 15]⟩,
        ⟨.and, [12, 16]⟩,
        ⟨.or, [14, 17]⟩],
      output := 18 }
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay C (by decide +kernel)
