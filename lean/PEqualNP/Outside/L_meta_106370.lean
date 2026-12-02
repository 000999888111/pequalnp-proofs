import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_106370 : PEqualNP.MetaComplexity.HasCircuitSize 2 (fun x : Fin 2 → Bool => x 0 && x 1) 1 := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩], 2⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp at hg
    subst hg
    simp
  · decide
  · decide
