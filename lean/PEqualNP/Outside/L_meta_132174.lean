import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132174 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9295429264826745984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
