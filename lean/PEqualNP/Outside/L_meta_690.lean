import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_690 : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) (i j : Fin m), (∀ i' j' : Fin m, i' ≠ j' → (S i' ∩ S j').card ≤ 1) → (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (w) false = true)) ⊆ S i → (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (w) false = true)) ⊆ S j → 2 ≤ (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (w) false = true)).card → i = j := by
  intro n m S C w i j hpair hi hj htwo
  by_contra hne
  have hsub : _ ⊆ S i ∩ S j := Finset.subset_inter hi hj
  have hle := Finset.card_le_card hsub
  have hone := hpair i j hne
  omega
