import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17738_1
    (hX4And :
      have wv := PEqualNP.BlindGate.wireValue;
      have ic := PEqualNP.SplitCount.InConeOrSelf (26 : ℕ);
      have x2 : (Fin (26 : ℕ) → Bool) → Prop := fun (f : Fin (26 : ℕ) → Bool) =>
        ∃ (a b : Fin (13 : ℕ)), a ∈ PEqualNP.HeptadCover.singerLines3 b ∧ f (Fin.castAdd (13 : ℕ) a) = Bool.true ∧ f (Fin.natAdd (13 : ℕ) b) = Bool.true;
      ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 x13 : ℕ),
        x3.size = (65 : ℕ) →
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 →
        (∀ g ∈ x3.gates, g.inputs.Nodup) →
        x3.output = (90 : ℕ) →
        x3.gates[(64 : ℕ)]? = Option.some { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [x4, x5] : PEqualNP.CircuitLowerBounds.Gate } →
        (26 : ℕ) ≤ x4 ∧ x4 < (90 : ℕ) →
        (26 : ℕ) ≤ x5 ∧ x5 < (90 : ℕ) →
        x4 ≠ x5 →
        PEqualNP.ReadTwo.isAnd x3 (x4 - (26 : ℕ)) →
        (∀ (a b : Fin (13 : ℕ)), a ∈ PEqualNP.HeptadCover.singerLines3 b →
          wv x3 (26 : ℕ) (PEqualNP.EdgeOwnership.pairInput (Fin.castAdd (13 : ℕ) a) (Fin.natAdd (13 : ℕ) b)) x4 = Bool.true ∧
          wv x3 (26 : ℕ) (PEqualNP.EdgeOwnership.pairInput (Fin.castAdd (13 : ℕ) a) (Fin.natAdd (13 : ℕ) b)) x5 = Bool.true) →
        (∀ (f : Fin (26 : ℕ) → Bool), Maximal (fun (g : Fin (26 : ℕ) → Bool) => ¬x2 g) f → wv x3 (26 : ℕ) f (if f (13 : Fin (26 : ℕ)) = Bool.true then x4 else x5) = Bool.false) →
        x13 < (64 : ℕ) →
        ic x3 x13 (x4 - (26 : ℕ)) →
        ic x3 x13 (x5 - (26 : ℕ)) →
        ∃ (c : PEqualNP.CircuitLowerBounds.Circuit) (u v : ℕ),
          c.size ≤ (63 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) c ∧ (∀ g ∈ c.gates, g.inputs.Nodup) ∧
          u ≠ v ∧ u < (26 : ℕ) + c.size ∧ v < (26 : ℕ) + c.size ∧
          ∀ (f : Fin (26 : ℕ) → Bool), wv c (26 : ℕ) f u = wv x3 (26 : ℕ) f x4 ∧ wv c (26 : ℕ) f v = wv x3 (26 : ℕ) f x5)
    (hX4Or :
      have wv := PEqualNP.BlindGate.wireValue;
      have ic := PEqualNP.SplitCount.InConeOrSelf (26 : ℕ);
      have x2 : (Fin (26 : ℕ) → Bool) → Prop := fun (f : Fin (26 : ℕ) → Bool) =>
        ∃ (a b : Fin (13 : ℕ)), a ∈ PEqualNP.HeptadCover.singerLines3 b ∧ f (Fin.castAdd (13 : ℕ) a) = Bool.true ∧ f (Fin.natAdd (13 : ℕ) b) = Bool.true;
      ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 x13 : ℕ),
        x3.size = (65 : ℕ) →
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 →
        (∀ g ∈ x3.gates, g.inputs.Nodup) →
        x3.output = (90 : ℕ) →
        x3.gates[(64 : ℕ)]? = Option.some { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [x4, x5] : PEqualNP.CircuitLowerBounds.Gate } →
        (26 : ℕ) ≤ x4 ∧ x4 < (90 : ℕ) →
        (26 : ℕ) ≤ x5 ∧ x5 < (90 : ℕ) →
        x4 ≠ x5 →
        PEqualNP.ReadTwo.isOr x3 (x4 - (26 : ℕ)) →
        (∀ (a b : Fin (13 : ℕ)), a ∈ PEqualNP.HeptadCover.singerLines3 b →
          wv x3 (26 : ℕ) (PEqualNP.EdgeOwnership.pairInput (Fin.castAdd (13 : ℕ) a) (Fin.natAdd (13 : ℕ) b)) x4 = Bool.true ∧
          wv x3 (26 : ℕ) (PEqualNP.EdgeOwnership.pairInput (Fin.castAdd (13 : ℕ) a) (Fin.natAdd (13 : ℕ) b)) x5 = Bool.true) →
        (∀ (f : Fin (26 : ℕ) → Bool), Maximal (fun (g : Fin (26 : ℕ) → Bool) => ¬x2 g) f → wv x3 (26 : ℕ) f (if f (13 : Fin (26 : ℕ)) = Bool.true then x4 else x5) = Bool.false) →
        x13 < (64 : ℕ) →
        ic x3 x13 (x4 - (26 : ℕ)) →
        ic x3 x13 (x5 - (26 : ℕ)) →
        ∃ (c : PEqualNP.CircuitLowerBounds.Circuit) (u v : ℕ),
          c.size ≤ (63 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) c ∧ (∀ g ∈ c.gates, g.inputs.Nodup) ∧
          u ≠ v ∧ u < (26 : ℕ) + c.size ∧ v < (26 : ℕ) + c.size ∧
          ∀ (f : Fin (26 : ℕ) → Bool), wv c (26 : ℕ) f u = wv x3 (26 : ℕ) f x4 ∧ wv c (26 : ℕ) f v = wv x3 (26 : ℕ) f x5) :
    have x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ)); have x2 : (Fin (26 : ℕ) → Bool) → Prop := fun (x2 : Fin (26 : ℕ) → Bool) => ∃ (x3 : Fin (13 : ℕ)) (x4 : Fin (13 : ℕ)), x1 x3 x4 ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (13 : ℕ) x4) = Bool.true; ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 : ℕ),   x3.size = (65 : ℕ) →     PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 →       (∀ x8 ∈ x3.gates, x8.inputs.Nodup) →         x3.output = (90 : ℕ) →           x3.gates[(64 : ℕ)]? = Option.some { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [x4, x5] : PEqualNP.CircuitLowerBounds.Gate } →             (∀ (x11 x12 : Fin (13 : ℕ)),                 x1 x11 x12 →                   have x14 : Fin (26 : ℕ) → Bool := fun (x14 : Fin (26 : ℕ)) => Decidable.decide (x14 = Fin.castAdd (13 : ℕ) x11 ∨ x14 = Fin.natAdd (13 : ℕ) x12);                   PEqualNP.BlindGate.wireValue x3 (26 : ℕ) x14 x4 = Bool.true ∧ PEqualNP.BlindGate.wireValue x3 (26 : ℕ) x14 x5 = Bool.true) →               (∀ (x12 : Fin (26 : ℕ) → Bool), Maximal (fun (x13 : Fin (26 : ℕ) → Bool) => ¬x2 x13) x12 → PEqualNP.BlindGate.wireValue x3 (26 : ℕ) x12 (if x12 (13 : Fin (26 : ℕ)) = Bool.true then x4 else x5) = Bool.false) → (∃ x13 < (64 : ℕ), (26 : ℕ) ≤ x4 ∧ (26 : ℕ) ≤ x5 ∧ PEqualNP.SplitCount.InConeOrSelf (26 : ℕ) x3 x13 (x4 - (26 : ℕ)) ∧ PEqualNP.SplitCount.InConeOrSelf (26 : ℕ) x3 x13 (x5 - (26 : ℕ))) → ∃ (x14 : PEqualNP.CircuitLowerBounds.Circuit) (x15 : ℕ) (x16 : ℕ), x14.size ≤ (63 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x14 ∧ (∀ x17 ∈ x14.gates, x17.inputs.Nodup) ∧ x15 ≠ x16 ∧ x15 < (26 : ℕ) + x14.size ∧ x16 < (26 : ℕ) + x14.size ∧ ∀ (x17 : Fin (26 : ℕ) → Bool), PEqualNP.BlindGate.wireValue x14 (26 : ℕ) x17 x15 = PEqualNP.BlindGate.wireValue x3 (26 : ℕ) x17 x4 ∧ PEqualNP.BlindGate.wireValue x14 (26 : ℕ) x17 x16 = PEqualNP.BlindGate.wireValue x3 (26 : ℕ) x17 x5 := by
  intro x1 x2 C x4 x5 hSz hAO hNodup hOut hG64 hPos hNeg hCone
  rcases hCone with ⟨x13, hx13Lt, hx4Ge, hx5Ge, hIc4, hIc5⟩
  have hSingerIff : ∀ (a b : Fin (13 : ℕ)), a ∈ PEqualNP.HeptadCover.singerLines3 b ↔ x1 a b := by
    decide
  have hga64 : PEqualNP.MetaComplexity.NestedCover.gateAt C (64 : ℕ) =
      { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [x4, x5] : PEqualNP.CircuitLowerBounds.Gate } := by
    change C.gates.getD (64 : ℕ) _ = _
    rw [List.getD_eq_getElem?_getD, hG64]
    rfl
  have h64Lt : (64 : ℕ) < C.gates.length := by
    change C.gates.length = (65 : ℕ) at hSz
    omega
  have hx4Lt : x4 < (90 : ℕ) := by
    have h := hAO.2.1 (64 : ℕ) h64Lt x4 (by rw [hga64]; exact List.mem_cons.mpr (Or.inl rfl))
    omega
  have hx5Lt : x5 < (90 : ℕ) := by
    have h := hAO.2.1 (64 : ℕ) h64Lt x5 (by rw [hga64]; exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl)))
    omega
  have hNe : x4 ≠ x5 := by
    have hnd := hNodup _ (List.mem_of_getElem? hG64)
    have h1 := (List.nodup_cons.mp hnd).1
    exact fun hEq => h1 (List.mem_singleton.mpr hEq)
  have hPredEq : (fun (g : Fin (26 : ℕ) → Bool) =>
      ¬∃ (a b : Fin (13 : ℕ)), a ∈ PEqualNP.HeptadCover.singerLines3 b ∧ g (Fin.castAdd (13 : ℕ) a) = Bool.true ∧ g (Fin.natAdd (13 : ℕ) b) = Bool.true) =
      (fun (g : Fin (26 : ℕ) → Bool) => ¬x2 g) := by
    funext g
    apply propext
    constructor
    · intro h hEx
      rcases hEx with ⟨a, b, hab, ha, hb⟩
      exact h ⟨a, b, (hSingerIff a b).mpr hab, ha, hb⟩
    · intro h hEx
      rcases hEx with ⟨a, b, hab, ha, hb⟩
      exact h ⟨a, b, (hSingerIff a b).mp hab, ha, hb⟩
  have hPos' : ∀ (a b : Fin (13 : ℕ)), a ∈ PEqualNP.HeptadCover.singerLines3 b →
      PEqualNP.BlindGate.wireValue C (26 : ℕ) (PEqualNP.EdgeOwnership.pairInput (Fin.castAdd (13 : ℕ) a) (Fin.natAdd (13 : ℕ) b)) x4 = Bool.true ∧
      PEqualNP.BlindGate.wireValue C (26 : ℕ) (PEqualNP.EdgeOwnership.pairInput (Fin.castAdd (13 : ℕ) a) (Fin.natAdd (13 : ℕ) b)) x5 = Bool.true :=
    fun a b hab => hPos a b ((hSingerIff a b).mp hab)
  have hNeg' : ∀ (f : Fin (26 : ℕ) → Bool),
      Maximal (fun (g : Fin (26 : ℕ) → Bool) =>
        ¬∃ (a b : Fin (13 : ℕ)), a ∈ PEqualNP.HeptadCover.singerLines3 b ∧ g (Fin.castAdd (13 : ℕ) a) = Bool.true ∧ g (Fin.natAdd (13 : ℕ) b) = Bool.true) f →
      PEqualNP.BlindGate.wireValue C (26 : ℕ) f (if f (13 : Fin (26 : ℕ)) = Bool.true then x4 else x5) = Bool.false := by
    intro f hf
    rw [hPredEq] at hf
    exact hNeg f hf
  have hk4Lt : x4 - (26 : ℕ) < C.gates.length := by
    change C.gates.length = (65 : ℕ) at hSz
    omega
  have hga4 : PEqualNP.MetaComplexity.NestedCover.gateAt C (x4 - (26 : ℕ)) = C.gates[x4 - (26 : ℕ)]'hk4Lt :=
    List.getD_eq_getElem _ _ hk4Lt
  rcases hAO.1 (C.gates[x4 - (26 : ℕ)]'hk4Lt) (List.getElem_mem hk4Lt) with h4And | h4Or
  · exact hX4And C x4 x5 x13 hSz hAO hNodup hOut hG64 ⟨hx4Ge, hx4Lt⟩ ⟨hx5Ge, hx5Lt⟩ hNe ⟨hk4Lt, by rw [hga4]; exact h4And⟩ hPos' hNeg' hx13Lt hIc4 hIc5
  · exact hX4Or C x4 x5 x13 hSz hAO hNodup hOut hG64 ⟨hx4Ge, hx4Lt⟩ ⟨hx5Ge, hx5Lt⟩ hNe ⟨hk4Lt, by rw [hga4]; exact h4Or⟩ hPos' hNeg' hx13Lt hIc4 hIc5
