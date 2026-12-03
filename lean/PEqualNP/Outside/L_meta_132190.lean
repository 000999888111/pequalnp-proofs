import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132190 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446721719506561963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
