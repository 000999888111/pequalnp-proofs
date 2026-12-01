import PEqualNP.Defs

set_option maxRecDepth 60000 in
theorem PEqualNP.Outside.L_pcx_081 : ∀ (S : Finset (Fin 4)) (b : Bool), S.Nonempty → ((Finset.univ : Finset ((Fin 4 → Bool) × (Fin 4 → Bool))).filter (fun p => PEqualNP.ProofComplexity.ipGadget p.1 = false ∧ PEqualNP.ProofComplexity.ipGadget p.2 = true ∧ (decide (Odd (S.filter (fun j => p.1 j = true)).card) = b ∨ decide (Odd (S.filter (fun j => p.2 j = true)).card) = b))).card ≤ 48 := by
  decide +kernel
