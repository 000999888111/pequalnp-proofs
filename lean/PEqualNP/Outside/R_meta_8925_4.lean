import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8925_4
    (hOutAnd :
      have x1 : Finset (Fin (13 : ℕ)) → List Bool := fun (Q : Finset (Fin (13 : ℕ))) => PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q);
      have x2 : Finset (Finset (Fin (13 : ℕ))) := PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3;
      ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : Finset ℕ),
        have x5 : ℕ → PEqualNP.CircuitLowerBounds.Gate := PEqualNP.MetaComplexity.NestedCover.gateAt x3;
        have x6 : List Bool → ℕ → Bool := PEqualNP.LowMerge.wireVal x3;
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 →
        (38 : ℕ) ≤ x3.size →
        x3.size < (64 : ℕ) →
        (26 : ℕ) ≤ x3.output ∧ x3.output < (26 : ℕ) + x3.size →
        PEqualNP.ReadTwo.isAnd x3 (x3.output - (26 : ℕ)) →
        (8 : ℕ) ≤ PEqualNP.ReadTwo.nAnd x3 ∧ (18 : ℕ) ≤ PEqualNP.ReadTwo.nOr x3 →
        (∀ g ∈ x3.gates, g.inputs.getD (0 : ℕ) (0 : ℕ) ≠ g.inputs.getD (1 : ℕ) (0 : ℕ)) →
        (2 : ℕ) ≤ PEqualNP.TopForm.andPairs (26 : ℕ) x3 →
        (∀ i < x3.size, (x5 i).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ w ∈ (x5 i).inputs, ∃ Q ∈ x2, x6 (x1 Q) ((26 : ℕ) + i) ≠ x6 (x1 Q) w) →
        (∀ g ∈ x4, PEqualNP.ReadTwo.isAnd x3 g ∧ ∀ Q ∈ x2, x6 (x1 Q) ((26 : ℕ) + g) = Bool.false) →
        x4.Nonempty →
        (2 : ℕ) * x4.card ≤ x3.size + (1 : ℕ) →
        (∀ (y : List Bool), y.length = (26 : ℕ) → (x3.eval y = Bool.true ↔ ∃ g ∈ x4, x6 y ((26 : ℕ) + g) = Bool.true)) →
        ∃ (x17 : Finset (Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ)))),
          (x17.biUnion fun b => b.1 ×ˢ b.2) ⊆ PEqualNP.HeptadCover.incidences PEqualNP.HeptadCover.singerLines3 ∧
          (∀ (p l : Fin (13 : ℕ)), p ∈ PEqualNP.HeptadCover.singerLines3 l → (∃ g ∈ x4, x6 (PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) p l) ((26 : ℕ) + g) = Bool.true) → (p, l) ∈ x17.biUnion fun b => b.1 ×ˢ b.2) ∧
          ∑ b ∈ x17, (b.1.card + b.2.card) ≤ x3.size + (1 : ℕ))
    (hOutOr :
      have x1 : Finset (Fin (13 : ℕ)) → List Bool := fun (Q : Finset (Fin (13 : ℕ))) => PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q);
      have x2 : Finset (Finset (Fin (13 : ℕ))) := PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3;
      ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : Finset ℕ),
        have x5 : ℕ → PEqualNP.CircuitLowerBounds.Gate := PEqualNP.MetaComplexity.NestedCover.gateAt x3;
        have x6 : List Bool → ℕ → Bool := PEqualNP.LowMerge.wireVal x3;
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 →
        (38 : ℕ) ≤ x3.size →
        x3.size < (64 : ℕ) →
        (26 : ℕ) ≤ x3.output ∧ x3.output < (26 : ℕ) + x3.size →
        PEqualNP.ReadTwo.isOr x3 (x3.output - (26 : ℕ)) →
        (8 : ℕ) ≤ PEqualNP.ReadTwo.nAnd x3 ∧ (18 : ℕ) ≤ PEqualNP.ReadTwo.nOr x3 →
        (∀ g ∈ x3.gates, g.inputs.getD (0 : ℕ) (0 : ℕ) ≠ g.inputs.getD (1 : ℕ) (0 : ℕ)) →
        (2 : ℕ) ≤ PEqualNP.TopForm.andPairs (26 : ℕ) x3 →
        (∀ i < x3.size, (x5 i).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ w ∈ (x5 i).inputs, ∃ Q ∈ x2, x6 (x1 Q) ((26 : ℕ) + i) ≠ x6 (x1 Q) w) →
        (∀ g ∈ x4, PEqualNP.ReadTwo.isAnd x3 g ∧ ∀ Q ∈ x2, x6 (x1 Q) ((26 : ℕ) + g) = Bool.false) →
        x4.Nonempty →
        (2 : ℕ) * x4.card ≤ x3.size + (1 : ℕ) →
        (∀ (y : List Bool), y.length = (26 : ℕ) → (x3.eval y = Bool.true ↔ ∃ g ∈ x4, x6 y ((26 : ℕ) + g) = Bool.true)) →
        ∃ (x17 : Finset (Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ)))),
          (x17.biUnion fun b => b.1 ×ˢ b.2) ⊆ PEqualNP.HeptadCover.incidences PEqualNP.HeptadCover.singerLines3 ∧
          (∀ (p l : Fin (13 : ℕ)), p ∈ PEqualNP.HeptadCover.singerLines3 l → (∃ g ∈ x4, x6 (PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) p l) ((26 : ℕ) + g) = Bool.true) → (p, l) ∈ x17.biUnion fun b => b.1 ×ˢ b.2) ∧
          ∑ b ∈ x17, (b.1.card + b.2.card) ≤ x3.size + (1 : ℕ)) :
    have x1 : Finset (Fin (13 : ℕ)) → List Bool := fun (x1 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x2 : Fin (13 : ℕ)) => Decidable.decide (x2 ∈ x1)) ++ List.ofFn fun (x2 : Fin (13 : ℕ)) => Decidable.decide (x2 ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x1); have x2 : Finset (Finset (Fin (13 : ℕ))) := PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3; ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : Finset ℕ),   have x5 : ℕ → PEqualNP.CircuitLowerBounds.Gate := PEqualNP.MetaComplexity.NestedCover.gateAt x3;   have x6 : List Bool → ℕ → Bool := PEqualNP.LowMerge.wireVal x3;   PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 → (38 : ℕ) ≤ x3.size → x3.size < (64 : ℕ) → (8 : ℕ) ≤ PEqualNP.ReadTwo.nAnd x3 ∧ (18 : ℕ) ≤ PEqualNP.ReadTwo.nOr x3 → (∀ x11 ∈ x3.gates, x11.inputs.getD (0 : ℕ) (0 : ℕ) ≠ x11.inputs.getD (1 : ℕ) (0 : ℕ)) → (2 : ℕ) ≤ PEqualNP.TopForm.andPairs (26 : ℕ) x3 → (∀ x13 < x3.size, (x5 x13).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ x16 ∈ (x5 x13).inputs, ∃ x18 ∈ x2, x6 (x1 x18) ((26 : ℕ) + x13) ≠ x6 (x1 x18) x16) → (∀ x14 ∈ x4, x14 < x3.size ∧ (x5 x14).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∀ x16 ∈ x2, x6 (x1 x16) ((26 : ℕ) + x14) = Bool.false) → (2 : ℕ) * x4.card ≤ x3.size + (1 : ℕ) → (∀ (x16 : List Bool), x16.length = (26 : ℕ) → (x3.eval x16 = Bool.true ↔ ∃ x18 ∈ x4, x6 x16 ((26 : ℕ) + x18) = Bool.true)) → ∃ (x17 : Finset (Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ)))), (x17.biUnion fun (x18 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) => x18.1 ×ˢ x18.2) ⊆ PEqualNP.HeptadCover.incidences PEqualNP.HeptadCover.singerLines3 ∧ (∀ (x18 x19 : Fin (13 : ℕ)), x18 ∈ PEqualNP.HeptadCover.singerLines3 x19 → (∃ x21 ∈ x4, x6 (PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) x18 x19) ((26 : ℕ) + x21) = Bool.true) → (x18, x19) ∈ x17.biUnion fun (x22 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) => x22.1 ×ˢ x22.2) ∧ ∑ x18 ∈ x17, (x18.1.card + x18.2.card) ≤ x3.size + (1 : ℕ) := by
  intro x1 x2 x3 x4 x5 x6 hAO hGe38 hLt64 hAndOr hNoSelf hAP hStrict hX4 hCard hEval
  by_cases hSomeInc : ∃ (p l : Fin (13 : ℕ)), p ∈ PEqualNP.HeptadCover.singerLines3 l ∧ ∃ g ∈ x4, x6 (PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) p l) ((26 : ℕ) + g) = Bool.true
  · rcases hSomeInc with ⟨p0, l0, _, g0, hg0, hg0Val⟩
    have hx4Ne : x4.Nonempty := ⟨g0, hg0⟩
    let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
      fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
    have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool),
        (gs.foldl step s).length = s.length + gs.length := by
      intro gs
      induction gs using List.reverseRecOn with
      | nil => intro s; rw [List.foldl_nil, List.length_nil, Nat.add_zero]
      | append_singleton gs g ih =>
        intro s
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        change ((gs.foldl step s) ++ [_]).length = s.length + (gs ++ [g]).length
        rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, ih s]
        omega
    have hPref : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
        i < s.length → (gs.foldl step s).getD i false = s.getD i false := by
      intro gs
      induction gs using List.reverseRecOn with
      | nil => intro s i _; rw [List.foldl_nil]
      | append_singleton gs g ih =>
        intro s i hi
        have hl : (gs.foldl step s).length = s.length + gs.length := hLen gs s
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        change ((gs.foldl step s) ++ [_]).getD i false = s.getD i false
        rw [List.getD_append _ _ _ _ (by omega)]
        exact ih s i hi
    have hPlLen : (PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) p0 l0).length = (26 : ℕ) := by
      change (List.ofFn (fun q : Fin (13 : ℕ) => decide (q = p0)) ++ List.ofFn (fun v : Fin (13 : ℕ) => decide (v = l0))).length = (26 : ℕ)
      rw [List.length_append, List.length_ofFn, List.length_ofFn]
    have hEvTrue : x3.eval (PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) p0 l0) = Bool.true :=
      (hEval _ hPlLen).mpr ⟨g0, hg0, hg0Val⟩
    have hOutLt : x3.output < (26 : ℕ) + x3.size := by
      by_contra hGe
      have hWL : (x3.gates.foldl step (PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) p0 l0)).length = (26 : ℕ) + x3.gates.length := by
        rw [hLen, hPlLen]
      have hDef : (x3.gates.foldl step (PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) p0 l0)).getD x3.output false = false :=
        List.getD_eq_default _ _ (by change ¬ x3.output < (26 : ℕ) + x3.gates.length at hGe; omega)
      change (x3.gates.foldl step (PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) p0 l0)).getD x3.output false = true at hEvTrue
      rw [hDef] at hEvTrue
      exact Bool.noConfusion hEvTrue
    have hQuadFalse : ∀ Q ∈ x2, x3.eval (x1 Q) = Bool.false := by
      intro Q hQ
      have hQLen : (x1 Q).length = (26 : ℕ) := by
        change ((List.ofFn fun a : Fin (13 : ℕ) => decide (a ∈ Q)) ++ List.ofFn fun b : Fin (13 : ℕ) => decide (b ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)).length = (26 : ℕ)
        rw [List.length_append, List.length_ofFn, List.length_ofFn]
      cases hEv : x3.eval (x1 Q)
      · rfl
      · rcases (hEval (x1 Q) hQLen).mp hEv with ⟨g, hg, hgT⟩
        have hgF := (hX4 g hg).2.2 Q hQ
        rw [hgF] at hgT
        exact Bool.noConfusion hgT
    have hMemQuad : ∀ (Q : Finset (Fin (13 : ℕ))),
        PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 Q →
        Q ∈ PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3 := by
      intro Q hQ
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Q, hQ.1⟩, hQ.2⟩
    have hOutGe : (26 : ℕ) ≤ x3.output := by
      by_contra hLt
      have hQp : ∀ (a : Fin (13 : ℕ)),
          PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 {a, a + (1 : Fin (13 : ℕ)), a + (2 : Fin (13 : ℕ)), a + (5 : Fin (13 : ℕ))} ∧
          a ∈ ({a, a + (1 : Fin (13 : ℕ)), a + (2 : Fin (13 : ℕ)), a + (5 : Fin (13 : ℕ))} : Finset (Fin (13 : ℕ))) := by decide
      have hQl : ∀ (b : Fin (13 : ℕ)),
          PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 {b + (10 : Fin (13 : ℕ)), b + (11 : Fin (13 : ℕ)), b + (12 : Fin (13 : ℕ)), b + (2 : Fin (13 : ℕ))} ∧
          b ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 {b + (10 : Fin (13 : ℕ)), b + (11 : Fin (13 : ℕ)), b + (12 : Fin (13 : ℕ)), b + (2 : Fin (13 : ℕ))} := by decide
      by_cases hw13 : x3.output < (13 : ℕ)
      · let a : Fin (13 : ℕ) := ⟨x3.output, hw13⟩
        let Q : Finset (Fin (13 : ℕ)) := {a, a + (1 : Fin (13 : ℕ)), a + (2 : Fin (13 : ℕ)), a + (5 : Fin (13 : ℕ))}
        have hQ := hQp a
        have h0 := hQuadFalse Q (hMemQuad Q hQ.1)
        have hQLen : (x1 Q).length = (26 : ℕ) := by
          change ((List.ofFn fun c : Fin (13 : ℕ) => decide (c ∈ Q)) ++ List.ofFn fun d : Fin (13 : ℕ) => decide (d ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)).length = (26 : ℕ)
          rw [List.length_append, List.length_ofFn, List.length_ofFn]
        have hP := hPref x3.gates (x1 Q) x3.output (by rw [hQLen]; omega)
        have hGet : (x1 Q).getD x3.output false = true := by
          change ((List.ofFn fun c : Fin (13 : ℕ) => decide (c ∈ Q)) ++ List.ofFn fun d : Fin (13 : ℕ) => decide (d ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)).getD x3.output false = true
          rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hw13), List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hw13), List.getElem_ofFn]
          exact decide_eq_true hQ.2
        change (x3.gates.foldl step (x1 Q)).getD x3.output false = false at h0
        rw [hP, hGet] at h0
        exact Bool.noConfusion h0
      · let b : Fin (13 : ℕ) := ⟨x3.output - (13 : ℕ), by omega⟩
        let Q : Finset (Fin (13 : ℕ)) := {b + (10 : Fin (13 : ℕ)), b + (11 : Fin (13 : ℕ)), b + (12 : Fin (13 : ℕ)), b + (2 : Fin (13 : ℕ))}
        have hQ := hQl b
        have h0 := hQuadFalse Q (hMemQuad Q hQ.1)
        have hQLen : (x1 Q).length = (26 : ℕ) := by
          change ((List.ofFn fun c : Fin (13 : ℕ) => decide (c ∈ Q)) ++ List.ofFn fun d : Fin (13 : ℕ) => decide (d ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)).length = (26 : ℕ)
          rw [List.length_append, List.length_ofFn, List.length_ofFn]
        have hP := hPref x3.gates (x1 Q) x3.output (by rw [hQLen]; omega)
        have hGet : (x1 Q).getD x3.output false = true := by
          change ((List.ofFn fun c : Fin (13 : ℕ) => decide (c ∈ Q)) ++ List.ofFn fun d : Fin (13 : ℕ) => decide (d ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)).getD x3.output false = true
          rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
          exact decide_eq_true hQ.2
        change (x3.gates.foldl step (x1 Q)).getD x3.output false = false at h0
        rw [hP, hGet] at h0
        exact Bool.noConfusion h0
    have hkLt : x3.output - (26 : ℕ) < x3.gates.length := by
      change x3.output < (26 : ℕ) + x3.gates.length at hOutLt
      omega
    have hga : PEqualNP.MetaComplexity.NestedCover.gateAt x3 (x3.output - (26 : ℕ)) = x3.gates[x3.output - (26 : ℕ)]'hkLt :=
      List.getD_eq_getElem _ _ hkLt
    have hX4' : ∀ g ∈ x4, PEqualNP.ReadTwo.isAnd x3 g ∧ ∀ Q ∈ x2, x6 (x1 Q) ((26 : ℕ) + g) = Bool.false :=
      fun g hg => ⟨⟨(hX4 g hg).1, (hX4 g hg).2.1⟩, (hX4 g hg).2.2⟩
    rcases hAO.1 (x3.gates[x3.output - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt) with hA | hO
    · exact hOutAnd x3 x4 hAO hGe38 hLt64 ⟨hOutGe, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hA⟩ hAndOr hNoSelf hAP hStrict hX4' hx4Ne hCard hEval
    · exact hOutOr x3 x4 hAO hGe38 hLt64 ⟨hOutGe, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hO⟩ hAndOr hNoSelf hAP hStrict hX4' hx4Ne hCard hEval
  · refine ⟨(∅ : Finset (Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ)))), ?_, ?_, ?_⟩
    · intro pl hpl
      rw [Finset.biUnion_empty] at hpl
      exact False.elim (Finset.notMem_empty pl hpl)
    · intro p l hpl hEx
      exact False.elim (hSomeInc ⟨p, l, hpl, hEx⟩)
    · rw [Finset.sum_empty]
      exact Nat.zero_le _
