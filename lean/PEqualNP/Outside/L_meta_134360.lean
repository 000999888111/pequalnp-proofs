import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134360

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.or, [0, 1]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [3, 5]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.and, [0, 6]⟩,
   ⟨.not, [11]⟩,
   ⟨.or, [7, 12]⟩,
   ⟨.and, [10, 13]⟩,
   ⟨.or, [9, 15]⟩,
   ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134360

theorem PEqualNP.Outside.L_meta_134360 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1297036692583149584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_134360.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134360.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
