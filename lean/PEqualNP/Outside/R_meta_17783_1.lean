import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17783_1
    (hHasOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →
        (26 : ℕ) ≤ x2 ∧ x2 < (26 : ℕ) + x1.size →
        (26 : ℕ) ≤ x3 ∧ x3 < (26 : ℕ) + x1.size →
        x2 ≠ x3 →
        PEqualNP.ReadTwo.isOr x1 (x2 - (26 : ℕ)) →
        have x8 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3;
        have x9 : ℕ → List Bool → Prop := fun (w : ℕ) (inp : List Bool) =>
          ∃ g, PEqualNP.ReadTwo.isAnd x1 g ∧ PEqualNP.CleanedNonEdge.OrReaches (26 : ℕ) x1 w g ∧ PEqualNP.CircuitLowerBounds.wireValue x1 inp ((26 : ℕ) + g) = Bool.true;
        have x10 : ℕ → Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (w : ℕ) (p l : Fin (13 : ℕ)) =>
          x9 w (PEqualNP.GenericRejection.incidenceInput {p} {l});
        (∀ (p l : Fin (13 : ℕ)), p ∈ x8 l → x10 x2 p l ∨ x10 x3 p l) →
        (∀ (Q : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle x8 Q →
          ¬(x9 x2 (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines x8 Q)) ∨
            x9 x3 (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines x8 Q)))) →
        (∃ (p l : Fin (13 : ℕ)), p ∈ x8 l ∧ x10 x2 p l ∧ ¬x10 x3 p l) →
        (∃ (p l : Fin (13 : ℕ)), p ∈ x8 l ∧ x10 x3 p l ∧ ¬x10 x2 p l) →
        (∃ (S : Finset ℕ), S.card = (3 : ℕ) ∧ ∀ g ∈ S, PEqualNP.ReadTwo.isAnd x1 g ∧
          ∃ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 g).inputs, (26 : ℕ) ≤ w ∧ PEqualNP.ReadTwo.isAnd x1 (w - (26 : ℕ))) →
        PEqualNP.ReadTwo.isAnd x1 (x1.size - (1 : ℕ)) →
        (63 : ℕ) ≤ x1.size)
    (hBothAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →
        (26 : ℕ) ≤ x2 ∧ x2 < (26 : ℕ) + x1.size →
        (26 : ℕ) ≤ x3 ∧ x3 < (26 : ℕ) + x1.size →
        x2 ≠ x3 →
        PEqualNP.ReadTwo.isAnd x1 (x2 - (26 : ℕ)) →
        PEqualNP.ReadTwo.isAnd x1 (x3 - (26 : ℕ)) →
        have x8 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3;
        have x9 : ℕ → List Bool → Prop := fun (w : ℕ) (inp : List Bool) =>
          ∃ g, PEqualNP.ReadTwo.isAnd x1 g ∧ PEqualNP.CleanedNonEdge.OrReaches (26 : ℕ) x1 w g ∧ PEqualNP.CircuitLowerBounds.wireValue x1 inp ((26 : ℕ) + g) = Bool.true;
        have x10 : ℕ → Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (w : ℕ) (p l : Fin (13 : ℕ)) =>
          x9 w (PEqualNP.GenericRejection.incidenceInput {p} {l});
        (∀ (p l : Fin (13 : ℕ)), p ∈ x8 l → x10 x2 p l ∨ x10 x3 p l) →
        (∀ (Q : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle x8 Q →
          ¬(x9 x2 (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines x8 Q)) ∨
            x9 x3 (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines x8 Q)))) →
        (∃ (p l : Fin (13 : ℕ)), p ∈ x8 l ∧ x10 x2 p l ∧ ¬x10 x3 p l) →
        (∃ (p l : Fin (13 : ℕ)), p ∈ x8 l ∧ x10 x3 p l ∧ ¬x10 x2 p l) →
        (∃ (S : Finset ℕ), S.card = (3 : ℕ) ∧ ∀ g ∈ S, PEqualNP.ReadTwo.isAnd x1 g ∧
          ∃ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 g).inputs, (26 : ℕ) ≤ w ∧ PEqualNP.ReadTwo.isAnd x1 (w - (26 : ℕ))) →
        PEqualNP.ReadTwo.isAnd x1 (x1.size - (1 : ℕ)) →
        (63 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x1 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →       x2 < (26 : ℕ) + x1.size →         x3 < (26 : ℕ) + x1.size →           have x8 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3;           have x9 : ℕ → List Bool → Prop := fun (x9 : ℕ) (x10 : List Bool) => ∃ x11 < x1.size, PEqualNP.CleanedNonEdge.OrReaches (26 : ℕ) x1 x9 x11 ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x11).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.CircuitLowerBounds.wireValue x1 x10 ((26 : ℕ) + x11) = Bool.true;           have x10 : ℕ → Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x10 : ℕ) (x11 x12 : Fin (13 : ℕ)) => x9 x10 (PEqualNP.GenericRejection.incidenceInput {x11} {x12});           (∀ (x11 x12 : Fin (13 : ℕ)), x11 ∈ x8 x12 → x10 x2 x11 x12 ∨ x10 x3 x11 x12) → (∀ (x12 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle x8 x12 → ¬(x9 x2 (PEqualNP.GenericRejection.incidenceInput x12 (PEqualNP.HeptadCover.missLines x8 x12)) ∨ x9 x3 (PEqualNP.GenericRejection.incidenceInput x12 (PEqualNP.HeptadCover.missLines x8 x12)))) → (∃ (x13 : Fin (13 : ℕ)) (x14 : Fin (13 : ℕ)), x13 ∈ x8 x14 ∧ x10 x2 x13 x14 ∧ ¬x10 x3 x13 x14) → (∃ (x14 : Fin (13 : ℕ)) (x15 : Fin (13 : ℕ)), x14 ∈ x8 x15 ∧ x10 x3 x14 x15 ∧ ¬x10 x2 x14 x15) → (∃ (x15 : Finset ℕ), x15.card = (3 : ℕ) ∧ ∀ x16 ∈ x15, x16 < x1.size ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x16).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∃ x18 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x16).inputs, (26 : ℕ) ≤ x18 ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x18 - (26 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and → (63 : ℕ) ≤ x1.size := by
  intro C x2 x3 hMono hRB hx2Lt hx3Lt x8 x9 x10 hCov hQuad hOnly2 hOnly3 hThreeAA hLastAnd
  let x9' : ℕ → List Bool → Prop := fun (w : ℕ) (inp : List Bool) =>
    ∃ g, PEqualNP.ReadTwo.isAnd C g ∧ PEqualNP.CleanedNonEdge.OrReaches (26 : ℕ) C w g ∧ PEqualNP.CircuitLowerBounds.wireValue C inp ((26 : ℕ) + g) = Bool.true
  have hx9Iff : ∀ (w : ℕ) (inp : List Bool), x9 w inp ↔ x9' w inp := by
    intro w inp
    constructor
    · rintro ⟨g, hgLt, hOrR, hOp, hVal⟩
      exact ⟨g, ⟨hgLt, hOp⟩, hOrR, hVal⟩
    · rintro ⟨g, ⟨hgLt, hOp⟩, hOrR, hVal⟩
      exact ⟨g, hgLt, hOrR, hOp, hVal⟩
  have hx2Ge : (26 : ℕ) ≤ x2 := by
    rcases hOnly2 with ⟨p, l, _, ⟨g, _, hOrR, _, _⟩, _⟩
    exact hOrR.1
  have hx3Ge : (26 : ℕ) ≤ x3 := by
    rcases hOnly3 with ⟨p, l, _, ⟨g, _, hOrR, _, _⟩, _⟩
    exact hOrR.1
  have hNe : x2 ≠ x3 := by
    intro hEq
    subst hEq
    rcases hOnly2 with ⟨p, l, _, h2, hNot2⟩
    exact hNot2 h2
  have hk2Lt : x2 - (26 : ℕ) < C.gates.length := by
    change x2 < (26 : ℕ) + C.gates.length at hx2Lt
    omega
  have hk3Lt : x3 - (26 : ℕ) < C.gates.length := by
    change x3 < (26 : ℕ) + C.gates.length at hx3Lt
    omega
  have hLastAnd' : PEqualNP.ReadTwo.isAnd C (C.size - (1 : ℕ)) := by
    refine ⟨?_, hLastAnd⟩
    change C.gates.length - (1 : ℕ) < C.gates.length
    omega
  have hThreeAA' : ∃ (S : Finset ℕ), S.card = (3 : ℕ) ∧ ∀ g ∈ S, PEqualNP.ReadTwo.isAnd C g ∧
      ∃ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C g).inputs, (26 : ℕ) ≤ w ∧ PEqualNP.ReadTwo.isAnd C (w - (26 : ℕ)) := by
    rcases hThreeAA with ⟨S, hCard, hS⟩
    refine ⟨S, hCard, fun g hg => ?_⟩
    rcases hS g hg with ⟨hgLt, hgOp, w, hwMem, hwGe, hwOp⟩
    have hwLt : w < (26 : ℕ) + g := hRB g hgLt w hwMem
    have hwgLt : w - (26 : ℕ) < C.gates.length := by
      change g < C.gates.length at hgLt
      omega
    exact ⟨⟨hgLt, hgOp⟩, w, hwMem, hwGe, ⟨hwgLt, hwOp⟩⟩
  have hCov' : ∀ (p l : Fin (13 : ℕ)), p ∈ x8 l →
      x9' x2 (PEqualNP.GenericRejection.incidenceInput {p} {l}) ∨
      x9' x3 (PEqualNP.GenericRejection.incidenceInput {p} {l}) := by
    intro p l hpl
    rcases hCov p l hpl with h2 | h3
    · exact Or.inl ((hx9Iff _ _).mp h2)
    · exact Or.inr ((hx9Iff _ _).mp h3)
  have hQuad' : ∀ (Q : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle x8 Q →
      ¬(x9' x2 (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines x8 Q)) ∨
        x9' x3 (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines x8 Q))) := by
    intro Q hQ hOr
    refine hQuad Q hQ ?_
    rcases hOr with h2 | h3
    · exact Or.inl ((hx9Iff _ _).mpr h2)
    · exact Or.inr ((hx9Iff _ _).mpr h3)
  have hOnly2' : ∃ (p l : Fin (13 : ℕ)), p ∈ x8 l ∧
      x9' x2 (PEqualNP.GenericRejection.incidenceInput {p} {l}) ∧
      ¬x9' x3 (PEqualNP.GenericRejection.incidenceInput {p} {l}) := by
    rcases hOnly2 with ⟨p, l, hpl, h2, hNot3⟩
    exact ⟨p, l, hpl, (hx9Iff _ _).mp h2, fun h3 => hNot3 ((hx9Iff _ _).mpr h3)⟩
  have hOnly3' : ∃ (p l : Fin (13 : ℕ)), p ∈ x8 l ∧
      x9' x3 (PEqualNP.GenericRejection.incidenceInput {p} {l}) ∧
      ¬x9' x2 (PEqualNP.GenericRejection.incidenceInput {p} {l}) := by
    rcases hOnly3 with ⟨p, l, hpl, h3, hNot2⟩
    exact ⟨p, l, hpl, (hx9Iff _ _).mp h3, fun h2 => hNot2 ((hx9Iff _ _).mpr h2)⟩
  have hga2 : PEqualNP.MetaComplexity.NestedCover.gateAt C (x2 - (26 : ℕ)) = C.gates[x2 - (26 : ℕ)]'hk2Lt :=
    List.getD_eq_getElem _ _ hk2Lt
  have hga3 : PEqualNP.MetaComplexity.NestedCover.gateAt C (x3 - (26 : ℕ)) = C.gates[x3 - (26 : ℕ)]'hk3Lt :=
    List.getD_eq_getElem _ _ hk3Lt
  rcases (hMono (C.gates[x2 - (26 : ℕ)]'hk2Lt) (List.getElem_mem hk2Lt)).1 with h2And | h2Or
  · rcases (hMono (C.gates[x3 - (26 : ℕ)]'hk3Lt) (List.getElem_mem hk3Lt)).1 with h3And | h3Or
    · exact hBothAnd C x2 x3 hMono hRB ⟨hx2Ge, hx2Lt⟩ ⟨hx3Ge, hx3Lt⟩ hNe
        ⟨hk2Lt, by rw [hga2]; exact h2And⟩ ⟨hk3Lt, by rw [hga3]; exact h3And⟩
        hCov' hQuad' hOnly2' hOnly3' hThreeAA' hLastAnd'
    · exact hHasOr C x3 x2 hMono hRB ⟨hx3Ge, hx3Lt⟩ ⟨hx2Ge, hx2Lt⟩ hNe.symm
        ⟨hk3Lt, by rw [hga3]; exact h3Or⟩
        (fun p l hpl => (hCov' p l hpl).symm)
        (fun Q hQ hOr => hQuad' Q hQ hOr.symm)
        hOnly3' hOnly2' hThreeAA' hLastAnd'
  · exact hHasOr C x2 x3 hMono hRB ⟨hx2Ge, hx2Lt⟩ ⟨hx3Ge, hx3Lt⟩ hNe
      ⟨hk2Lt, by rw [hga2]; exact h2Or⟩
      hCov' hQuad' hOnly2' hOnly3' hThreeAA' hLastAnd'
