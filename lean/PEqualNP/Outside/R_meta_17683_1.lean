import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17683_1
    (hBothSmall :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),
        x2 ≠ x3 →
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →
        x2 < (26 : ℕ) + x1.size →
        x3 < (26 : ℕ) + x1.size →
        have x8 : ℕ → Finset (Fin (13 : ℕ)) → Bool := fun (x8 : ℕ) (x9 : Finset (Fin (13 : ℕ))) => PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput x9 (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x9)) x8;
        have x9 : ℕ → Finset (Fin (13 : ℕ) × Fin (13 : ℕ)) := fun (x9 : ℕ) => {x10 : Fin (13 : ℕ) × Fin (13 : ℕ) | x10.1 ∉ PEqualNP.HeptadCover.singerLines3 x10.2 ∧ PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput {x10.1} {x10.2}) x9 = Bool.true};
        (x9 x2).card ≤ (12 : ℕ) →
        (x9 x3).card ≤ (12 : ℕ) →
        PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x2 : PEqualNP.CircuitLowerBounds.Circuit } →
        PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x3 : PEqualNP.CircuitLowerBounds.Circuit } →
        (∀ (x13 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x13 → x8 x2 x13 = Bool.false ∨ x8 x3 x13 = Bool.false) →
        (∃ (x14 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x14 ∧ x8 x2 x14 = Bool.false ∧ x8 x3 x14 = Bool.true) →
        (∃ (x15 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x15 ∧ x8 x3 x15 = Bool.false ∧ x8 x2 x15 = Bool.true) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size)
    (hSecondLarge :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),
        x2 ≠ x3 →
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →
        x2 < (26 : ℕ) + x1.size →
        x3 < (26 : ℕ) + x1.size →
        have x8 : ℕ → Finset (Fin (13 : ℕ)) → Bool := fun (x8 : ℕ) (x9 : Finset (Fin (13 : ℕ))) => PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput x9 (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x9)) x8;
        have x9 : ℕ → Finset (Fin (13 : ℕ) × Fin (13 : ℕ)) := fun (x9 : ℕ) => {x10 : Fin (13 : ℕ) × Fin (13 : ℕ) | x10.1 ∉ PEqualNP.HeptadCover.singerLines3 x10.2 ∧ PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput {x10.1} {x10.2}) x9 = Bool.true};
        (x9 x2).card ≤ (12 : ℕ) →
        (13 : ℕ) ≤ (x9 x3).card →
        PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x2 : PEqualNP.CircuitLowerBounds.Circuit } →
        PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x3 : PEqualNP.CircuitLowerBounds.Circuit } →
        (∀ (x13 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x13 → x8 x2 x13 = Bool.false ∨ x8 x3 x13 = Bool.false) →
        (∃ (x14 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x14 ∧ x8 x2 x14 = Bool.false ∧ x8 x3 x14 = Bool.true) →
        (∃ (x15 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x15 ∧ x8 x3 x15 = Bool.false ∧ x8 x2 x15 = Bool.true) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ), PEqualNP.MetaComplexity.Monotone2 x1 → PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 → x2 < (26 : ℕ) + x1.size → x3 < (26 : ℕ) + x1.size → have x8 : ℕ → Finset (Fin (13 : ℕ)) → Bool := fun (x8 : ℕ) (x9 : Finset (Fin (13 : ℕ))) => PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput x9 (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x9)) x8; have x9 : ℕ → Finset (Fin (13 : ℕ) × Fin (13 : ℕ)) := fun (x9 : ℕ) => {x10 : Fin (13 : ℕ) × Fin (13 : ℕ) | x10.1 ∉ PEqualNP.HeptadCover.singerLines3 x10.2 ∧ PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput {x10.1} {x10.2}) x9 = Bool.true}; (x9 x2).card ≤ (12 : ℕ) → PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x2 : PEqualNP.CircuitLowerBounds.Circuit } → PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x3 : PEqualNP.CircuitLowerBounds.Circuit } → (∀ (x13 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x13 → x8 x2 x13 = Bool.false ∨ x8 x3 x13 = Bool.false) → (∃ (x14 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x14 ∧ x8 x2 x14 = Bool.false ∧ x8 x3 x14 = Bool.true) → (∃ (x15 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x15 ∧ x8 x3 x15 = Bool.false ∧ x8 x2 x15 = Bool.true) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and → (63 : ℕ) ≤ x1.size := by
  intro x1 x2 x3 hM hRB hx2 hx3 x8 x9 hc2 hR2 hR3 hDisj hQ1 hQ2 hLast
  have hne : x2 ≠ x3 := by
    intro heq
    subst heq
    rcases hQ1 with ⟨q, _, hf, ht⟩
    rw [hf] at ht
    cases ht
  rcases Nat.lt_or_ge (x9 x3).card 13 with hc3 | hc3
  · exact hBothSmall x1 x2 x3 hne hM hRB hx2 hx3 hc2 (Nat.le_of_lt_succ hc3) hR2 hR3 hDisj hQ1 hQ2 hLast
  · exact hSecondLarge x1 x2 x3 hne hM hRB hx2 hx3 hc2 hc3 hR2 hR3 hDisj hQ1 hQ2 hLast

