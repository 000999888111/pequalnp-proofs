import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.HeptadCover PEqualNP.LowMerge
open PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover

theorem PEqualNP.Outside.R_meta_8925_656
    (chargeMatching :
      let quadInput (Q : Finset (Fin 13)) :=
        (List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++
        List.ofFn fun l : Fin 13 => decide (l ∈ missLines singerLines3 Q)
      ∀ C : Circuit, IsAO2 26 C →
        38 ≤ C.size → C.size < 64 →
        (8 ≤ PEqualNP.ReadTwo.nAnd C ∧ 18 ≤ PEqualNP.ReadTwo.nOr C) →
        (∀ g ∈ C.gates, g.inputs.getD 0 0 ≠ g.inputs.getD 1 0) →
        2 ≤ andPairs 26 C →
        (∀ j < C.size, (gateAt C j).op = GateOp.and →
          ∀ w ∈ (gateAt C j).inputs,
            ∃ Q ∈ quadrangles singerLines3,
              wireVal C (quadInput Q) (26 + j) ≠ wireVal C (quadInput Q) w) →
        (∀ Q ∈ quadrangles singerLines3, C.eval (quadInput Q) = false) →
        let E := (incidences singerLines3).filter
          (fun e => C.eval (pointLineInput 13 13 e.1 e.2) = true)
        ∀ M ⊆ E, Set.InjOn (fun e : Fin 13 × Fin 13 => e.1) (↑M : Set (Fin 13 × Fin 13)) →
          Set.InjOn (fun e : Fin 13 × Fin 13 => e.2) (↑M : Set (Fin 13 × Fin 13)) →
          E.card + M.card ≤ C.size + 1)
    (centresFromMatchings :
      ∀ (E : Finset (Fin 13 × Fin 13)) (B : ℕ),
        (∀ M ⊆ E, Set.InjOn (fun e : Fin 13 × Fin 13 => e.1) (↑M : Set (Fin 13 × Fin 13)) →
          Set.InjOn (fun e : Fin 13 × Fin 13 => e.2) (↑M : Set (Fin 13 × Fin 13)) → E.card + M.card ≤ B) →
        ∃ T : Finset (Fin 13 ⊕ Fin 13),
          (∀ e ∈ E, Sum.inl e.1 ∈ T ∨ Sum.inr e.2 ∈ T) ∧ E.card + T.card ≤ B)
    (buildStars :
      ∀ (E : Finset (Fin 13 × Fin 13)) (T : Finset (Fin 13 ⊕ Fin 13)),
        (∀ e ∈ E, Sum.inl e.1 ∈ T ∨ Sum.inr e.2 ∈ T) →
        ∃ F : Finset (Finset (Fin 13) × Finset (Fin 13)),
          F.biUnion (fun r => r.1 ×ˢ r.2) = E ∧
          (∑ r ∈ F, (r.1.card + r.2.card)) ≤ E.card + T.card) :
    have x1 : Finset (Fin (13 : ℕ)) → List Bool := fun (x1 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x2 : Fin (13 : ℕ)) => Decidable.decide (x2 ∈ x1)) ++ List.ofFn fun (x2 : Fin (13 : ℕ)) => Decidable.decide (x2 ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x1); have x2 : Finset (Finset (Fin (13 : ℕ))) := PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3; ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : Finset ℕ),   have x5 : ℕ → PEqualNP.CircuitLowerBounds.Gate := PEqualNP.MetaComplexity.NestedCover.gateAt x3;   have x6 : List Bool → ℕ → Bool := PEqualNP.LowMerge.wireVal x3;   PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 → (38 : ℕ) ≤ x3.size → x3.size < (64 : ℕ) → (8 : ℕ) ≤ PEqualNP.ReadTwo.nAnd x3 ∧ (18 : ℕ) ≤ PEqualNP.ReadTwo.nOr x3 → (∀ x11 ∈ x3.gates, x11.inputs.getD (0 : ℕ) (0 : ℕ) ≠ x11.inputs.getD (1 : ℕ) (0 : ℕ)) → (2 : ℕ) ≤ PEqualNP.TopForm.andPairs (26 : ℕ) x3 → (∀ x13 < x3.size, (x5 x13).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ x16 ∈ (x5 x13).inputs, ∃ x18 ∈ x2, x6 (x1 x18) ((26 : ℕ) + x13) ≠ x6 (x1 x18) x16) → (∀ x14 ∈ x4, x14 < x3.size ∧ (x5 x14).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∀ x16 ∈ x2, x6 (x1 x16) ((26 : ℕ) + x14) = Bool.false) → (2 : ℕ) * x4.card ≤ x3.size + (1 : ℕ) → (∀ (x16 : List Bool), x16.length = (26 : ℕ) → (x3.eval x16 = Bool.true ↔ ∃ x18 ∈ x4, x6 x16 ((26 : ℕ) + x18) = Bool.true)) → ∃ (x17 : Finset (Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ)))), (x17.biUnion fun (x18 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) => x18.1 ×ˢ x18.2) ⊆ PEqualNP.HeptadCover.incidences PEqualNP.HeptadCover.singerLines3 ∧ (∀ (x18 x19 : Fin (13 : ℕ)), x18 ∈ PEqualNP.HeptadCover.singerLines3 x19 → (∃ x21 ∈ x4, x6 (PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) x18 x19) ((26 : ℕ) + x21) = Bool.true) → (x18, x19) ∈ x17.biUnion fun (x22 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) => x22.1 ×ˢ x22.2) ∧ ∑ x18 ∈ x17, (x18.1.card + x18.2.card) ≤ x3.size + (1 : ℕ) := by
  intro quadInput quad C X gate wire hAO hslo hshi hCounts hDistinct hNested hStrict
    hSelected _hCard hEval
  have hQuadLen (Q : Finset (Fin 13)) : (quadInput Q).length = 26 := by
    change (List.ofFn _ ++ List.ofFn _ : List Bool).length = 26
    simp only [List.length_append, List.length_ofFn]
  have hReject (Q : Finset (Fin 13)) (hQ : Q ∈ quad) : C.eval (quadInput Q) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hTrue
    obtain ⟨g, hg, hon⟩ := (hEval _ (hQuadLen Q)).mp hTrue
    have hoff := (hSelected g hg).2.2 Q hQ
    exact Bool.noConfusion (hoff.symm.trans hon)
  let E := (incidences singerLines3).filter
    (fun e => C.eval (pointLineInput 13 13 e.1 e.2) = true)
  obtain ⟨T, hT, hBound⟩ := centresFromMatchings E _
    (chargeMatching C hAO hslo hshi hCounts hDistinct hNested hStrict hReject)
  obtain ⟨F, hF, hCost⟩ := buildStars E T hT
  refine ⟨F, ?_, ?_, hCost.trans hBound⟩
  · rw [hF]
    exact Finset.filter_subset _ _
  · intro p l hInc hTrue
    rw [hF]
    unfold E
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInc⟩, ?_⟩
    exact (hEval _ (by rfl)).mpr hTrue
