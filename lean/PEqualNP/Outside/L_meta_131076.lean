import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_131076 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (747325258607884524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  let C : Circuit :=
    ⟨[⟨.and, [2, 5]⟩,
      ⟨.or, [0, 3]⟩,
      ⟨.or, [1, 4]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.not, [6]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [8, 9]⟩,
      ⟨.and, [0, 8]⟩,
      ⟨.or, [2, 13]⟩,
      ⟨.and, [10, 14]⟩,
      ⟨.or, [11, 15]⟩,
      ⟨.and, [12, 16]⟩], 17⟩
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay C (by
    dsimp only [C]
    decide +kernel)
