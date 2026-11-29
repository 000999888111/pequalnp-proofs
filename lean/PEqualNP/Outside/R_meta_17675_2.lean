import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17675_2
    (hHasOr :
      have x1 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3;
      have x2 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Prop := fun (S : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => PEqualNP.HeptadCover.IsFree (PEqualNP.HeptadCover.incidences x1) S ∧ S.toRight.card ≤ (3 : ℕ) ∧ (∀ (l : Fin (13 : ℕ)), (S.toLeft ∩ x1 l).card ≤ (2 : ℕ)) ∧ ∀ (p : Fin (13 : ℕ)), {l ∈ S.toRight | p ∈ x1 l}.card ≤ (2 : ℕ);
      ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 C →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) C →
        (26 : ℕ) ≤ x6 →
        (26 : ℕ) ≤ x7 ∧ x7 < (26 : ℕ) + C.size →
        x6 ≠ x7 →
        PEqualNP.ReadTwo.isOr C (x6 - (26 : ℕ)) →
        (¬∃ (a b : ℕ), PEqualNP.ReadTwo.isAnd C a ∧ PEqualNP.ReadTwo.isAnd C b ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) C a b) →
        have wv : ℕ → Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Bool := fun (w : ℕ) (S : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => (C.wires (PEqualNP.GenericRejection.incidenceInput S.toLeft S.toRight)).getD w Bool.false;
        (∀ (p l : Fin (13 : ℕ)), p ∈ x1 l → (wv x6 {Sum.inl p, Sum.inr l} && wv x7 {Sum.inl p, Sum.inr l}) = Bool.true) →
        (∀ (A B : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), A.card ≤ (2 : ℕ) → B.card ≤ (2 : ℕ) → x2 (A ∪ B) → (wv x6 A && wv x7 B) = Bool.false) →
        (∀ w ∈ [x6, x7], ∃ (S : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), S.card ≤ (2 : ℕ) ∧ x2 S ∧ wv w S = Bool.true) →
        PEqualNP.ReadTwo.isAnd C (C.size - (1 : ℕ)) →
        (63 : ℕ) ≤ C.size)
    (hBothAnd :
      have x1 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3;
      have x2 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Prop := fun (S : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => PEqualNP.HeptadCover.IsFree (PEqualNP.HeptadCover.incidences x1) S ∧ S.toRight.card ≤ (3 : ℕ) ∧ (∀ (l : Fin (13 : ℕ)), (S.toLeft ∩ x1 l).card ≤ (2 : ℕ)) ∧ ∀ (p : Fin (13 : ℕ)), {l ∈ S.toRight | p ∈ x1 l}.card ≤ (2 : ℕ);
      ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 C →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) C →
        (26 : ℕ) ≤ x6 →
        (26 : ℕ) ≤ x7 →
        x6 ≠ x7 →
        PEqualNP.ReadTwo.isAnd C (x6 - (26 : ℕ)) →
        PEqualNP.ReadTwo.isAnd C (x7 - (26 : ℕ)) →
        (¬∃ (a b : ℕ), PEqualNP.ReadTwo.isAnd C a ∧ PEqualNP.ReadTwo.isAnd C b ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) C a b) →
        have wv : ℕ → Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Bool := fun (w : ℕ) (S : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => (C.wires (PEqualNP.GenericRejection.incidenceInput S.toLeft S.toRight)).getD w Bool.false;
        (∀ (p l : Fin (13 : ℕ)), p ∈ x1 l → (wv x6 {Sum.inl p, Sum.inr l} && wv x7 {Sum.inl p, Sum.inr l}) = Bool.true) →
        (∀ (A B : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), A.card ≤ (2 : ℕ) → B.card ≤ (2 : ℕ) → x2 (A ∪ B) → (wv x6 A && wv x7 B) = Bool.false) →
        (∀ w ∈ [x6, x7], ∃ (S : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), S.card ≤ (2 : ℕ) ∧ x2 S ∧ wv w S = Bool.true) →
        PEqualNP.ReadTwo.isAnd C (C.size - (1 : ℕ)) →
        (63 : ℕ) ≤ C.size) :
    have x1 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3; have x2 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Prop := fun (x2 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => PEqualNP.HeptadCover.IsFree (PEqualNP.HeptadCover.incidences x1) x2 ∧ x2.toRight.card ≤ (3 : ℕ) ∧ (∀ (x3 : Fin (13 : ℕ)), (x2.toLeft ∩ x1 x3).card ≤ (2 : ℕ)) ∧ ∀ (x3 : Fin (13 : ℕ)), {x4 ∈ x2.toRight | x3 ∈ x1 x4}.card ≤ (2 : ℕ); have x3 : PEqualNP.CircuitLowerBounds.Circuit → ℕ → Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Bool := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : ℕ) (x5 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => (x3.wires (PEqualNP.GenericRejection.incidenceInput x5.toLeft x5.toRight)).getD x4 Bool.false; have x4 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x4 : PEqualNP.CircuitLowerBounds.Circuit) => ¬∃ (x5 : ℕ) (x6 : ℕ), (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x5).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x6).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x4 x5 x6; ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x5 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x5 →       x4 x5 →         (∀ (x11 x12 : Fin (13 : ℕ)),             x11 ∈ x1 x12 →               have x14 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) := {Sum.inl x11, Sum.inr x12};               (x3 x5 x6 x14 && x3 x5 x7 x14) = Bool.true) →           (∀ (x12 x13 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), x12.card ≤ (2 : ℕ) → x13.card ≤ (2 : ℕ) → x2 (x12 ∪ x13) → (x3 x5 x6 x12 && x3 x5 x7 x13) = Bool.false) → (∀ x13 ∈ [x6, x7], ∃ (x15 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), x15.card ≤ (2 : ℕ) ∧ x2 x15 ∧ x3 x5 x13 x15 = Bool.true) → (PEqualNP.MetaComplexity.NestedCover.gateAt x5 (x5.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and → (63 : ℕ) ≤ x5.size := by
  intro x1 x2 x3 x4 C x6 x7 hMono hRB hNoAA hPos hNeg hEachBad hLastAnd
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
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
  let S0 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) := {Sum.inl (0 : Fin (13 : ℕ)), Sum.inr (0 : Fin (13 : ℕ))}
  let S1 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) := {Sum.inl (1 : Fin (13 : ℕ)), Sum.inr (1 : Fin (13 : ℕ))}
  let inp0 : List Bool := PEqualNP.GenericRejection.incidenceInput S0.toLeft S0.toRight
  let inp1 : List Bool := PEqualNP.GenericRejection.incidenceInput S1.toLeft S1.toRight
  have hLen0 : inp0.length = (26 : ℕ) := by decide
  have hLen1 : inp1.length = (26 : ℕ) := by decide
  have hDisj01 : ∀ w : Fin (26 : ℕ), !(inp0.getD w.val Bool.false && inp1.getD w.val Bool.false) = Bool.true := by decide
  have hPos0 : (x3 C x6 S0 && x3 C x7 S0) = Bool.true := hPos (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)) (by decide)
  have hPos1 : (x3 C x6 S1 && x3 C x7 S1) = Bool.true := hPos (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) (by decide)
  have hBound : ∀ w : ℕ, x3 C w S0 = Bool.true → x3 C w S1 = Bool.true → (26 : ℕ) ≤ w ∧ w < (26 : ℕ) + C.size := by
    intro w hw0 hw1
    constructor
    · by_contra hLt
      have hw26 : w < (26 : ℕ) := Nat.lt_of_not_ge hLt
      have h0 : inp0.getD w false = true := by
        have hP := hPref C.gates inp0 w (by rw [hLen0]; exact hw26)
        rw [← hP]
        exact hw0
      have h1 : inp1.getD w false = true := by
        have hP := hPref C.gates inp1 w (by rw [hLen1]; exact hw26)
        rw [← hP]
        exact hw1
      have hd := hDisj01 ⟨w, hw26⟩
      rw [h0, h1] at hd
      exact Bool.noConfusion hd
    · by_contra hGe
      have hGe' : (26 : ℕ) + C.gates.length ≤ w := by
        change ¬ w < (26 : ℕ) + C.gates.length at hGe
        omega
      have hL : (C.gates.foldl step inp0).length = (26 : ℕ) + C.gates.length := by rw [hLen, hLen0]
      have hDef : (C.gates.foldl step inp0).getD w false = false := List.getD_eq_default _ _ (by omega)
      change (C.gates.foldl step inp0).getD w false = true at hw0
      rw [hDef] at hw0
      exact Bool.noConfusion hw0
  have hx6B : (26 : ℕ) ≤ x6 ∧ x6 < (26 : ℕ) + C.size :=
    hBound x6 (Bool.and_eq_true_iff.mp hPos0).1 (Bool.and_eq_true_iff.mp hPos1).1
  have hx7B : (26 : ℕ) ≤ x7 ∧ x7 < (26 : ℕ) + C.size :=
    hBound x7 (Bool.and_eq_true_iff.mp hPos0).2 (Bool.and_eq_true_iff.mp hPos1).2
  have hNe : x6 ≠ x7 := by
    intro hEq
    rcases hEachBad x6 (List.mem_cons.mpr (Or.inl rfl)) with ⟨S, hCard, hS2, hSw⟩
    have hSS := hNeg S S hCard hCard (by rw [Finset.union_idempotent]; exact hS2)
    rw [← hEq, hSw] at hSS
    exact Bool.noConfusion hSS
  have hk6Lt : x6 - (26 : ℕ) < C.gates.length := by
    have := hx6B.2
    change x6 < (26 : ℕ) + C.gates.length at this
    omega
  have hk7Lt : x7 - (26 : ℕ) < C.gates.length := by
    have := hx7B.2
    change x7 < (26 : ℕ) + C.gates.length at this
    omega
  have hNoAA' : ¬∃ (a b : ℕ), PEqualNP.ReadTwo.isAnd C a ∧ PEqualNP.ReadTwo.isAnd C b ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) C a b := by
    rintro ⟨a, b, ha, hb, hCone⟩
    exact hNoAA ⟨a, b, ha.2, hb.2, hCone⟩
  have hLastAnd' : PEqualNP.ReadTwo.isAnd C (C.size - (1 : ℕ)) := by
    refine ⟨?_, hLastAnd⟩
    change C.gates.length - (1 : ℕ) < C.gates.length
    omega
  have hga6 : PEqualNP.MetaComplexity.NestedCover.gateAt C (x6 - (26 : ℕ)) = C.gates[x6 - (26 : ℕ)]'hk6Lt :=
    List.getD_eq_getElem _ _ hk6Lt
  have hga7 : PEqualNP.MetaComplexity.NestedCover.gateAt C (x7 - (26 : ℕ)) = C.gates[x7 - (26 : ℕ)]'hk7Lt :=
    List.getD_eq_getElem _ _ hk7Lt
  rcases (hMono (C.gates[x6 - (26 : ℕ)]'hk6Lt) (List.getElem_mem hk6Lt)).1 with h6And | h6Or
  · rcases (hMono (C.gates[x7 - (26 : ℕ)]'hk7Lt) (List.getElem_mem hk7Lt)).1 with h7And | h7Or
    · exact hBothAnd C x6 x7 hMono hRB hx6B.1 hx7B.1 hNe
        ⟨hk6Lt, by rw [hga6]; exact h6And⟩ ⟨hk7Lt, by rw [hga7]; exact h7And⟩
        hNoAA' hPos hNeg hEachBad hLastAnd'
    · refine hHasOr C x7 x6 hMono hRB hx7B.1 hx6B hNe.symm ⟨hk7Lt, by rw [hga7]; exact h7Or⟩ hNoAA' ?_ ?_ ?_ hLastAnd'
      · intro p l hpl
        rw [Bool.and_comm]
        exact hPos p l hpl
      · intro A B hA hB hAB
        rw [Bool.and_comm]
        exact hNeg B A hB hA (by rw [Finset.union_comm]; exact hAB)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw2
        · exact hEachBad w (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl)))
        · rcases List.mem_singleton.mp hw2 with rfl
          exact hEachBad w (List.mem_cons.mpr (Or.inl rfl))
  · exact hHasOr C x6 x7 hMono hRB hx6B.1 hx7B hNe ⟨hk6Lt, by rw [hga6]; exact h6Or⟩ hNoAA' hPos hNeg hEachBad hLastAnd'
