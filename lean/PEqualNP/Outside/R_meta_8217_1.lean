import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8217_1
    (hHasAnd :
      have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
      have x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x2 x3 : Fin (13 : ℕ)) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x2)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x3);
      have x3 : Finset (Fin (13 : ℕ)) → List Bool := fun (x3 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 ∈ x3)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (∀ x5 ∈ x3, x5 - x4 ∉ x1);
      have x4 : Finset (Fin (13 : ℕ)) → Prop := fun (x4 : Finset (Fin (13 : ℕ))) => x4.card = (4 : ℕ) ∧ ∀ (x5 : Fin (13 : ℕ)), {x6 ∈ x4 | x6 - x5 ∈ x1}.card ≤ (2 : ℕ);
      ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : ℕ),
        have x8 : ℕ → List Bool → Bool := fun (x8 : ℕ) (x9 : List Bool) => (x5.wires x9).getD x8 Bool.false;
        ((26 : ℕ) ≤ x6 ∧ (26 : ℕ) ≤ x7 ∧ x6 ≠ x7 ∧ PEqualNP.ReadTwo.isAnd x5 (x6 - (26 : ℕ)) ∧ x7 - (26 : ℕ) < x5.gates.length) →
        (PEqualNP.MetaComplexity.Monotone2 x5 ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x5 ∧ (∀ (x9 x10 : Fin (13 : ℕ)), x9 - x10 ∈ x1 → (x8 x6 (x2 x9 x10) && x8 x7 (x2 x9 x10)) = Bool.true) ∧ (∀ (x9 : Finset (Fin (13 : ℕ))), x4 x9 → (x8 x6 (x3 x9) && x8 x7 (x3 x9)) = Bool.false) ∧ (∃ (x9 : Finset (Fin (13 : ℕ))), x4 x9 ∧ x8 x6 (x3 x9) < x8 x7 (x3 x9)) ∧ ∃ (x9 : Finset (Fin (13 : ℕ))), x4 x9 ∧ x8 x7 (x3 x9) < x8 x6 (x3 x9)) →
        (¬∃ (x10 : ℕ) (x11 : ℕ), (PEqualNP.MetaComplexity.NestedCover.gateAt x5 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x5 x11).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x5 x10 x11) →
        List.countP (fun (x11 : PEqualNP.CircuitLowerBounds.Gate) => x11.op.eval []) x5.gates ≤ (12 : ℕ) →
        (63 : ℕ) ≤ x5.size)
    (hBothOr :
      have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
      have x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x2 x3 : Fin (13 : ℕ)) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x2)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x3);
      have x3 : Finset (Fin (13 : ℕ)) → List Bool := fun (x3 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 ∈ x3)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (∀ x5 ∈ x3, x5 - x4 ∉ x1);
      have x4 : Finset (Fin (13 : ℕ)) → Prop := fun (x4 : Finset (Fin (13 : ℕ))) => x4.card = (4 : ℕ) ∧ ∀ (x5 : Fin (13 : ℕ)), {x6 ∈ x4 | x6 - x5 ∈ x1}.card ≤ (2 : ℕ);
      ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : ℕ),
        have x8 : ℕ → List Bool → Bool := fun (x8 : ℕ) (x9 : List Bool) => (x5.wires x9).getD x8 Bool.false;
        ((26 : ℕ) ≤ x6 ∧ (26 : ℕ) ≤ x7 ∧ x6 ≠ x7 ∧ PEqualNP.ReadTwo.isOr x5 (x6 - (26 : ℕ)) ∧ PEqualNP.ReadTwo.isOr x5 (x7 - (26 : ℕ))) →
        (PEqualNP.MetaComplexity.Monotone2 x5 ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x5 ∧ (∀ (x9 x10 : Fin (13 : ℕ)), x9 - x10 ∈ x1 → (x8 x6 (x2 x9 x10) && x8 x7 (x2 x9 x10)) = Bool.true) ∧ (∀ (x9 : Finset (Fin (13 : ℕ))), x4 x9 → (x8 x6 (x3 x9) && x8 x7 (x3 x9)) = Bool.false) ∧ (∃ (x9 : Finset (Fin (13 : ℕ))), x4 x9 ∧ x8 x6 (x3 x9) < x8 x7 (x3 x9)) ∧ ∃ (x9 : Finset (Fin (13 : ℕ))), x4 x9 ∧ x8 x7 (x3 x9) < x8 x6 (x3 x9)) →
        (¬∃ (x10 : ℕ) (x11 : ℕ), (PEqualNP.MetaComplexity.NestedCover.gateAt x5 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x5 x11).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x5 x10 x11) →
        List.countP (fun (x11 : PEqualNP.CircuitLowerBounds.Gate) => x11.op.eval []) x5.gates ≤ (12 : ℕ) →
        (63 : ℕ) ≤ x5.size) :
    have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}; have x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x2 x3 : Fin (13 : ℕ)) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x2)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x3); have x3 : Finset (Fin (13 : ℕ)) → List Bool := fun (x3 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 ∈ x3)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (∀ x5 ∈ x3, x5 - x4 ∉ x1); have x4 : Finset (Fin (13 : ℕ)) → Prop := fun (x4 : Finset (Fin (13 : ℕ))) => x4.card = (4 : ℕ) ∧ ∀ (x5 : Fin (13 : ℕ)), {x6 ∈ x4 | x6 - x5 ∈ x1}.card ≤ (2 : ℕ); ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : ℕ),   have x8 : ℕ → List Bool → Bool := fun (x8 : ℕ) (x9 : List Bool) => (x5.wires x9).getD x8 Bool.false;   (PEqualNP.MetaComplexity.Monotone2 x5 ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x5 ∧ (∀ (x9 x10 : Fin (13 : ℕ)), x9 - x10 ∈ x1 → (x8 x6 (x2 x9 x10) && x8 x7 (x2 x9 x10)) = Bool.true) ∧ (∀ (x9 : Finset (Fin (13 : ℕ))), x4 x9 → (x8 x6 (x3 x9) && x8 x7 (x3 x9)) = Bool.false) ∧ (∃ (x9 : Finset (Fin (13 : ℕ))), x4 x9 ∧ x8 x6 (x3 x9) < x8 x7 (x3 x9)) ∧ ∃ (x9 : Finset (Fin (13 : ℕ))), x4 x9 ∧ x8 x7 (x3 x9) < x8 x6 (x3 x9)) → (¬∃ (x10 : ℕ) (x11 : ℕ), (PEqualNP.MetaComplexity.NestedCover.gateAt x5 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x5 x11).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x5 x10 x11) → List.countP (fun (x11 : PEqualNP.CircuitLowerBounds.Gate) => x11.op.eval []) x5.gates ≤ (12 : ℕ) → (63 : ℕ) ≤ x5.size := by
  intro x1 x2 x3 x4 C w1 w2 x8 hMain hNoChain hCnt
  have hMono := hMain.1
  have hRB := hMain.2.1
  have hEdges := hMain.2.2.1
  have hQuads := hMain.2.2.2.1
  have hQ1 := hMain.2.2.2.2.1
  have hQ2 := hMain.2.2.2.2.2
  have hNe : w1 ≠ w2 := by
    intro hEq
    rcases hQ1 with ⟨q1, _, hlt1⟩
    rw [hEq] at hlt1
    exact lt_irrefl _ hlt1
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
  have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool),
      (gs.foldl step s).length = s.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s; simp
    | append_singleton gs g ih =>
      intro s
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step, List.length_append, List.length_singleton]
      rw [ih s]
      omega
  have hPref : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
      i < s.length → (gs.foldl step s).getD i false = s.getD i false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s i _; rfl
    | append_singleton gs g ih =>
      intro s i hi
      have hl : (gs.foldl step s).length = s.length + gs.length := hLen gs s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).getD i false = s.getD i false
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih s i hi
  have hx2Len : ∀ (p l : Fin (13 : ℕ)), (x2 p l).length = (26 : ℕ) := by
    intro p l
    change (List.ofFn (fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = p)) ++ List.ofFn (fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = l))).length = (26 : ℕ)
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
  have hx2GetD : ∀ (p l : Fin (13 : ℕ)) (w : ℕ), w < (26 : ℕ) →
      (x2 p l).getD w false = (if w < (13 : ℕ) then decide (w = p.val) else decide (w - (13 : ℕ) = l.val)) := by
    intro p l w hw
    change (List.ofFn (fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = p)) ++ List.ofFn (fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = l))).getD w false = _
    by_cases h13 : w < (13 : ℕ)
    · rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact h13)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [h13, ↓reduceDIte, ↓reduceIte, Option.getD_some, Fin.ext_iff]
    · have hge13 : (13 : ℕ) ≤ w := Nat.le_of_not_lt h13
      have hsub : w - (13 : ℕ) < (13 : ℕ) := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; exact hge13), List.length_ofFn]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [hsub, h13, ↓reduceDIte, ↓reduceIte, Option.getD_some, Fin.ext_iff]
  have hZeroIn : (0 : Fin (13 : ℕ)) - (0 : Fin (13 : ℕ)) ∈ x1 := by
    change (0 : Fin (13 : ℕ)) - (0 : Fin (13 : ℕ)) ∈ ({(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))} : Finset (Fin (13 : ℕ)))
    decide
  have hOneIn : (1 : Fin (13 : ℕ)) - (1 : Fin (13 : ℕ)) ∈ x1 := by
    change (1 : Fin (13 : ℕ)) - (1 : Fin (13 : ℕ)) ∈ ({(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))} : Finset (Fin (13 : ℕ)))
    decide
  have hWireBounds : ∀ (w : ℕ), (∀ (p l : Fin (13 : ℕ)), p - l ∈ x1 → x8 w (x2 p l) = Bool.true) →
      (26 : ℕ) ≤ w ∧ w - (26 : ℕ) < C.gates.length := by
    intro w hw
    have h00 : x8 w (x2 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ))) = Bool.true := hw (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)) hZeroIn
    have h11 : x8 w (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ))) = Bool.true := hw (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) hOneIn
    have hLt : w < (26 : ℕ) + C.gates.length := by
      by_contra hge
      have hge : (26 : ℕ) + C.gates.length ≤ w := Nat.le_of_not_lt hge
      have hev : (C.gates.foldl step (x2 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)))).getD w false = true := h00
      have hl : (C.gates.foldl step (x2 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)))).length = (26 : ℕ) + C.gates.length := by
        rw [hLen, hx2Len]
      have hdf : (C.gates.foldl step (x2 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)))).getD w false = false :=
        List.getD_eq_default _ _ (by omega)
      rw [hdf] at hev
      exact Bool.noConfusion hev
    have hGe : (26 : ℕ) ≤ w := by
      by_contra hlt
      have hlt : w < (26 : ℕ) := Nat.lt_of_not_ge hlt
      have h00' : (x2 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ))).getD w false = true := by
        have hev : (C.gates.foldl step (x2 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)))).getD w false = true := h00
        rw [hPref C.gates (x2 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ))) w (by rw [hx2Len]; exact hlt)] at hev
        exact hev
      have h11' : (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ))).getD w false = true := by
        have hev : (C.gates.foldl step (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)))).getD w false = true := h11
        rw [hPref C.gates (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ))) w (by rw [hx2Len]; exact hlt)] at hev
        exact hev
      rw [hx2GetD (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)) w hlt] at h00'
      rw [hx2GetD (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) w hlt] at h11'
      by_cases h13 : w < (13 : ℕ)
      · simp only [h13, ↓reduceIte] at h00' h11'
        have h0eq : w = (0 : ℕ) := of_decide_eq_true h00'
        have h1eq : w = (1 : ℕ) := of_decide_eq_true h11'
        omega
      · simp only [h13, ↓reduceIte] at h00' h11'
        have h0eq : w - (13 : ℕ) = (0 : ℕ) := of_decide_eq_true h00'
        have h1eq : w - (13 : ℕ) = (1 : ℕ) := of_decide_eq_true h11'
        omega
    exact ⟨hGe, by omega⟩
  have hB1 := hWireBounds w1 (fun p l hpl => (Bool.and_eq_true _ _).mp (hEdges p l hpl) |>.1)
  have hB2 := hWireBounds w2 (fun p l hpl => (Bool.and_eq_true _ _).mp (hEdges p l hpl) |>.2)
  have hga1 : PEqualNP.MetaComplexity.NestedCover.gateAt C (w1 - (26 : ℕ)) = C.gates[w1 - (26 : ℕ)]'hB1.2 :=
    List.getD_eq_getElem _ _ hB1.2
  have hga2 : PEqualNP.MetaComplexity.NestedCover.gateAt C (w2 - (26 : ℕ)) = C.gates[w2 - (26 : ℕ)]'hB2.2 :=
    List.getD_eq_getElem _ _ hB2.2
  have hSplit :
      (∃ (a b : ℕ),
        ((26 : ℕ) ≤ a ∧ (26 : ℕ) ≤ b ∧ a ≠ b ∧ PEqualNP.ReadTwo.isAnd C (a - (26 : ℕ)) ∧ b - (26 : ℕ) < C.gates.length) ∧
        (PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) C ∧ (∀ (x9 x10 : Fin (13 : ℕ)), x9 - x10 ∈ x1 → (x8 a (x2 x9 x10) && x8 b (x2 x9 x10)) = Bool.true) ∧ (∀ (x9 : Finset (Fin (13 : ℕ))), x4 x9 → (x8 a (x3 x9) && x8 b (x3 x9)) = Bool.false) ∧ (∃ (x9 : Finset (Fin (13 : ℕ))), x4 x9 ∧ x8 a (x3 x9) < x8 b (x3 x9)) ∧ ∃ (x9 : Finset (Fin (13 : ℕ))), x4 x9 ∧ x8 b (x3 x9) < x8 a (x3 x9))) ∨
      ((26 : ℕ) ≤ w1 ∧ (26 : ℕ) ≤ w2 ∧ w1 ≠ w2 ∧ PEqualNP.ReadTwo.isOr C (w1 - (26 : ℕ)) ∧ PEqualNP.ReadTwo.isOr C (w2 - (26 : ℕ))) := by
    rcases (hMono (C.gates[w1 - (26 : ℕ)]'hB1.2) (List.getElem_mem hB1.2)).1 with hA1 | hO1
    · exact Or.inl ⟨w1, w2, ⟨hB1.1, hB2.1, hNe, ⟨hB1.2, by rw [hga1]; exact hA1⟩, hB2.2⟩, hMain⟩
    · rcases (hMono (C.gates[w2 - (26 : ℕ)]'hB2.2) (List.getElem_mem hB2.2)).1 with hA2 | hO2
      · exact Or.inl ⟨w2, w1, ⟨hB2.1, hB1.1, hNe.symm, ⟨hB2.2, by rw [hga2]; exact hA2⟩, hB1.2⟩,
          ⟨hMono, hRB, fun p l hpl => by rw [Bool.and_comm]; exact hEdges p l hpl, fun q hq => by rw [Bool.and_comm]; exact hQuads q hq, hQ2, hQ1⟩⟩
      · exact Or.inr ⟨hB1.1, hB2.1, hNe, ⟨hB1.2, by rw [hga1]; exact hO1⟩, ⟨hB2.2, by rw [hga2]; exact hO2⟩⟩
  rcases hSplit with ⟨a, b, hG, hM⟩ | hOr
  · exact hHasAnd C a b hG hM hNoChain hCnt
  · exact hBothOr C w1 w2 hOr hMain hNoChain hCnt
