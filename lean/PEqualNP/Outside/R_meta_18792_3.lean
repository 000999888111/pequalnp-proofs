import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18792_3
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : Fin (13 : ℕ)) (x4 : Bool),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (27 : ℕ) x1 →
        (27 : ℕ) ≤ x1.output ∧ x1.output < (27 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isAnd x1 (x1.output - (27 : ℕ)) →
        (2 : ℕ) ≤ PEqualNP.TopForm.andPairs (27 : ℕ) x1 →
        have x8 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
        have x9 : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → List Bool := fun (x9 x10 : Finset (Fin (13 : ℕ))) => ((List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x9)) ++ List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x10)) ++ [x4];
        (∀ (x10 x11 : Fin (13 : ℕ)), x10 - x11 ∈ x8 → x10 ≠ x2 ∨ x11 ≠ x3 → x1.eval (x9 {x10} {x11}) = Bool.true) →
        (∀ (x11 : Finset (Fin (13 : ℕ))), x11.card = (4 : ℕ) → (∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x11 | x14 - x13 ∈ x8}.card ≤ (2 : ℕ)) → x1.eval (x9 x11 {x14 : Fin (13 : ℕ) | ∀ x15 ∈ x11, x15 - x14 ∉ x8}) = Bool.false) →
        (∀ (x12 x13 x14 x15 : Fin (13 : ℕ)), x12 - x14 ∉ x8 → x12 - x15 ∉ x8 → x13 - x14 ∉ x8 → x13 - x15 ∉ x8 → x1.eval (x9 {x12, x13} {x14, x15}) = Bool.false) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : Fin (13 : ℕ)) (x4 : Bool),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (27 : ℕ) x1 →
        (27 : ℕ) ≤ x1.output ∧ x1.output < (27 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isOr x1 (x1.output - (27 : ℕ)) →
        (2 : ℕ) ≤ PEqualNP.TopForm.andPairs (27 : ℕ) x1 →
        have x8 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
        have x9 : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → List Bool := fun (x9 x10 : Finset (Fin (13 : ℕ))) => ((List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x9)) ++ List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x10)) ++ [x4];
        (∀ (x10 x11 : Fin (13 : ℕ)), x10 - x11 ∈ x8 → x10 ≠ x2 ∨ x11 ≠ x3 → x1.eval (x9 {x10} {x11}) = Bool.true) →
        (∀ (x11 : Finset (Fin (13 : ℕ))), x11.card = (4 : ℕ) → (∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x11 | x14 - x13 ∈ x8}.card ≤ (2 : ℕ)) → x1.eval (x9 x11 {x14 : Fin (13 : ℕ) | ∀ x15 ∈ x11, x15 - x14 ∉ x8}) = Bool.false) →
        (∀ (x12 x13 x14 x15 : Fin (13 : ℕ)), x12 - x14 ∉ x8 → x12 - x15 ∉ x8 → x13 - x14 ∉ x8 → x13 - x15 ∉ x8 → x1.eval (x9 {x12, x13} {x14, x15}) = Bool.false) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : Fin (13 : ℕ)) (x4 : Bool),   PEqualNP.MetaComplexity.Monotone2 x1 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (27 : ℕ) x1 →       (2 : ℕ) ≤ PEqualNP.TopForm.andPairs (27 : ℕ) x1 →         have x8 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};         have x9 : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → List Bool := fun (x9 x10 : Finset (Fin (13 : ℕ))) => ((List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x9)) ++ List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x10)) ++ [x4];         (∀ (x10 x11 : Fin (13 : ℕ)), x10 - x11 ∈ x8 → x10 ≠ x2 ∨ x11 ≠ x3 → x1.eval (x9 {x10} {x11}) = Bool.true) → (∀ (x11 : Finset (Fin (13 : ℕ))), x11.card = (4 : ℕ) → (∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x11 | x14 - x13 ∈ x8}.card ≤ (2 : ℕ)) → x1.eval (x9 x11 {x14 : Fin (13 : ℕ) | ∀ x15 ∈ x11, x15 - x14 ∉ x8}) = Bool.false) → (∀ (x12 x13 x14 x15 : Fin (13 : ℕ)), x12 - x14 ∉ x8 → x12 - x15 ∉ x8 → x13 - x14 ∉ x8 → x13 - x15 ∉ x8 → x1.eval (x9 {x12, x13} {x14, x15}) = Bool.false) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and → (63 : ℕ) ≤ x1.size := by
  intro C x2 x3 x4 hMono hRB hAP x8 x9 hInc hQuad h22 hLast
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
  have hx9Len : ∀ (A B : Finset (Fin (13 : ℕ))), (x9 A B).length = (27 : ℕ) := by
    intro A B
    dsimp only [x9]
    rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn, List.length_singleton]
  have hSomeTrue : ∃ (p : Fin (13 : ℕ)), C.eval (x9 {p} {p}) = true := by
    by_cases h0 : (0 : Fin (13 : ℕ)) = x2
    · refine ⟨(1 : Fin (13 : ℕ)), hInc (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) (by decide) (Or.inl ?_)⟩
      rw [← h0]; decide
    · exact ⟨(0 : Fin (13 : ℕ)), hInc (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)) (by decide) (Or.inl h0)⟩
  rcases hSomeTrue with ⟨pT, hpT⟩
  have hOutLt : C.output < (27 : ℕ) + C.size := by
    by_contra hge
    have hge : (27 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (x9 {pT} {pT})).getD C.output false = true := hpT
    have hl : (C.gates.foldl step (x9 {pT} {pT})).length = (27 : ℕ) + C.size := by
      rw [hLen, hx9Len]
      rfl
    have hdf : (C.gates.foldl step (x9 {pT} {pT})).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hNonIncL : ∀ (a : Fin (13 : ℕ)), a - (a + (2 : Fin (13 : ℕ))) ∉ x8 := by decide
  have hNonIncR : ∀ (b : Fin (13 : ℕ)), (b + (2 : Fin (13 : ℕ))) - b ∉ x8 := by decide
  have hOutGe : (27 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (27 : ℕ) := Nat.lt_of_not_ge hlt
    by_cases hlt13 : C.output < (13 : ℕ)
    · let a : Fin (13 : ℕ) := ⟨C.output, hlt13⟩
      let l : Fin (13 : ℕ) := a + (2 : Fin (13 : ℕ))
      have hna : a - l ∉ x8 := hNonIncL a
      have hF : (C.gates.foldl step (x9 {a, a} {l, l})).getD C.output false = false :=
        h22 a a l l hna hna hna hna
      rw [hPref C.gates _ C.output (by rw [hx9Len]; exact hlt)] at hF
      dsimp only [x9] at hF
      rw [List.getD_append _ _ _ _ (by rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega)] at hF
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hlt13)] at hF
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hF
      simp only [hlt13, ↓reduceDIte, Option.getD_some] at hF
      change decide (a ∈ ({a, a} : Finset (Fin (13 : ℕ)))) = false at hF
      rw [decide_eq_true (Finset.mem_insert_self a _)] at hF
      exact Bool.noConfusion hF
    · by_cases hlt26 : C.output < (26 : ℕ)
      · let b : Fin (13 : ℕ) := ⟨C.output - (13 : ℕ), by omega⟩
        let p : Fin (13 : ℕ) := b + (2 : Fin (13 : ℕ))
        have hnb : p - b ∉ x8 := hNonIncR b
        have hF : (C.gates.foldl step (x9 {p, p} {b, b})).getD C.output false = false :=
          h22 p p b b hnb hnb hnb hnb
        rw [hPref C.gates _ C.output (by rw [hx9Len]; exact hlt)] at hF
        dsimp only [x9] at hF
        rw [List.getD_append _ _ _ _ (by rw [List.length_append, List.length_ofFn, List.length_ofFn]; exact hlt26)] at hF
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_ofFn]; omega)] at hF
        rw [List.length_ofFn, List.getElem?_ofFn] at hF
        have hsub : C.output - (13 : ℕ) < (13 : ℕ) := by omega
        simp only [hsub, ↓reduceDIte, Option.getD_some] at hF
        change decide (b ∈ ({b, b} : Finset (Fin (13 : ℕ)))) = false at hF
        rw [decide_eq_true (Finset.mem_insert_self b _)] at hF
        exact Bool.noConfusion hF
      · have h26 : C.output = (26 : ℕ) := by omega
        have hT : (C.gates.foldl step (x9 {pT} {pT})).getD C.output false = true := hpT
        rw [hPref C.gates _ C.output (by rw [hx9Len]; exact hlt), h26] at hT
        dsimp only [x9] at hT
        rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_ofFn]; omega)] at hT
        simp only [List.length_append, List.length_ofFn] at hT
        change x4 = true at hT
        have hna0 : (0 : Fin (13 : ℕ)) - (2 : Fin (13 : ℕ)) ∉ x8 := hNonIncL (0 : Fin (13 : ℕ))
        have hF : (C.gates.foldl step (x9 {(0 : Fin (13 : ℕ)), (0 : Fin (13 : ℕ))} {(2 : Fin (13 : ℕ)), (2 : Fin (13 : ℕ))})).getD C.output false = false :=
          h22 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ)) hna0 hna0 hna0 hna0
        rw [hPref C.gates _ C.output (by rw [hx9Len]; exact hlt), h26] at hF
        dsimp only [x9] at hF
        rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_ofFn]; omega)] at hF
        simp only [List.length_append, List.length_ofFn] at hF
        change x4 = false at hF
        rw [hT] at hF
        exact Bool.noConfusion hF
  have hkLt : C.output - (27 : ℕ) < C.gates.length := by
    change C.output < (27 : ℕ) + C.gates.length at hOutLt
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (27 : ℕ)) = C.gates[C.output - (27 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases (hMono (C.gates[C.output - (27 : ℕ)]'hkLt) (List.getElem_mem hkLt)).1 with hAnd | hOr
  · exact hOutAnd C x2 x3 x4 hMono hRB ⟨hOutGe, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hAnd⟩ hAP hInc hQuad h22 hLast
  · exact hOutOr C x2 x3 x4 hMono hRB ⟨hOutGe, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hOr⟩ hAP hInc hQuad h22 hLast
