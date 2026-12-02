import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131171

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
   ⟨.and, [0, 4]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.and, [4, 6]⟩,
   ⟨.and, [2, 7]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.or, [8, 9]⟩,
   ⟨.not, [9]⟩,
   ⟨.not, [12]⟩,
   ⟨.and, [3, 13]⟩,
   ⟨.or, [10, 14]⟩,
   ⟨.and, [11, 15]⟩,
   ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131171

theorem PEqualNP.Outside.L_meta_131171 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12943569632449515279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨PEqualNP.Outside.L_meta_131171.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_131171.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
