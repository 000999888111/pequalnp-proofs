import PEqualNP.Library.Helpers.ReplayCol

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_131127 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654153570480204458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 3]⟩,
      ⟨.and, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩,
      ⟨.and, [3, 5]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩,
      ⟨.or, [0, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩ ?_
  decide +kernel
