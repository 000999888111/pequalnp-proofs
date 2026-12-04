import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16908_aux

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
     ⟨.not, [5]⟩,
     ⟨.or, [3, 7]⟩,
     ⟨.and, [4, 8]⟩,
     ⟨.or, [3, 5]⟩,
     ⟨.and, [1, 10]⟩,
     ⟨.or, [0, 11]⟩,
     ⟨.and, [2, 4]⟩,
     ⟨.or, [12, 13]⟩,
     ⟨.not, [14]⟩,
     ⟨.or, [9, 15]⟩,
     ⟨.or, [6, 16]⟩], 17⟩

end PEqualNP.Outside.L_lib_16908_aux

theorem PEqualNP.Outside.L_lib_16908 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18420199328984314357 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  open PEqualNP.Outside.L_lib_16908_aux in
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
