import PEqualNP.Defs

theorem PEqualNP.Outside.L_pcx_082 : ∀ (S : Finset (Fin 4)), S.Nonempty → ((Finset.univ : Finset ((Fin 4 → Bool) × (Fin 4 → Bool))).filter (fun p => PEqualNP.ProofComplexity.ipGadget p.1 = false ∧ PEqualNP.ProofComplexity.ipGadget p.2 = true ∧ Odd (S.filter (fun j => p.1 j ≠ p.2 j)).card)).card = 32 := by
  decide +kernel
