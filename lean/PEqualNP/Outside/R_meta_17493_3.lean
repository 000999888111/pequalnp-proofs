import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17493_3
    (hX2And :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →
        (26 : ℕ) ≤ x2 →
        PEqualNP.ReadTwo.isAnd x1 (x2 - (26 : ℕ)) →
        (26 : ℕ) ≤ x3 ∧ x3 < (26 : ℕ) + x1.size →
        x2 ≠ x3 →
        (∀ x8 ∈ x1.gates, x2 ∉ x8.inputs ∧ x3 ∉ x8.inputs) →
        have x9 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
        have x10 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x10 x11 : Fin (13 : ℕ)) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x10)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x11);
        have x11 : Finset (Fin (13 : ℕ)) → List Bool := fun (x11 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 ∈ x11)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (∀ x13 ∈ x11, x13 - x12 ∉ x9);
        have x12 : Finset (Fin (13 : ℕ)) → Prop := fun (x12 : Finset (Fin (13 : ℕ))) => x12.card = (4 : ℕ) ∧ ∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x12 | x14 - x13 ∈ x9}.card ≤ (2 : ℕ);
        have x13 : ℕ → List Bool → Bool := fun (x13 : ℕ) (x14 : List Bool) => (x1.wires x14).getD x13 Bool.false;
        (∀ (x14 x15 : Fin (13 : ℕ)), x14 - x15 ∈ x9 → x13 x2 (x10 x14 x15) = Bool.true ∨ x13 x3 (x10 x14 x15) = Bool.true) →
        (∀ (x15 : Finset (Fin (13 : ℕ))), x12 x15 → x13 x2 (x11 x15) = Bool.false ∧ x13 x3 (x11 x15) = Bool.false) →
        (∃ (x16 : Fin (13 : ℕ)) (x17 : Fin (13 : ℕ)), x16 - x17 ∈ x9 ∧ x13 x2 (x10 x16 x17) = Bool.true ∧ x13 x3 (x10 x16 x17) = Bool.false) →
        (∃ (x17 : Fin (13 : ℕ)) (x18 : Fin (13 : ℕ)), x17 - x18 ∈ x9 ∧ x13 x3 (x10 x17 x18) = Bool.true ∧ x13 x2 (x10 x17 x18) = Bool.false) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size)
    (hX2Or :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →
        (26 : ℕ) ≤ x2 →
        PEqualNP.ReadTwo.isOr x1 (x2 - (26 : ℕ)) →
        (26 : ℕ) ≤ x3 ∧ x3 < (26 : ℕ) + x1.size →
        x2 ≠ x3 →
        (∀ x8 ∈ x1.gates, x2 ∉ x8.inputs ∧ x3 ∉ x8.inputs) →
        have x9 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
        have x10 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x10 x11 : Fin (13 : ℕ)) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x10)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x11);
        have x11 : Finset (Fin (13 : ℕ)) → List Bool := fun (x11 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 ∈ x11)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (∀ x13 ∈ x11, x13 - x12 ∉ x9);
        have x12 : Finset (Fin (13 : ℕ)) → Prop := fun (x12 : Finset (Fin (13 : ℕ))) => x12.card = (4 : ℕ) ∧ ∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x12 | x14 - x13 ∈ x9}.card ≤ (2 : ℕ);
        have x13 : ℕ → List Bool → Bool := fun (x13 : ℕ) (x14 : List Bool) => (x1.wires x14).getD x13 Bool.false;
        (∀ (x14 x15 : Fin (13 : ℕ)), x14 - x15 ∈ x9 → x13 x2 (x10 x14 x15) = Bool.true ∨ x13 x3 (x10 x14 x15) = Bool.true) →
        (∀ (x15 : Finset (Fin (13 : ℕ))), x12 x15 → x13 x2 (x11 x15) = Bool.false ∧ x13 x3 (x11 x15) = Bool.false) →
        (∃ (x16 : Fin (13 : ℕ)) (x17 : Fin (13 : ℕ)), x16 - x17 ∈ x9 ∧ x13 x2 (x10 x16 x17) = Bool.true ∧ x13 x3 (x10 x16 x17) = Bool.false) →
        (∃ (x17 : Fin (13 : ℕ)) (x18 : Fin (13 : ℕ)), x17 - x18 ∈ x9 ∧ x13 x3 (x10 x17 x18) = Bool.true ∧ x13 x2 (x10 x17 x18) = Bool.false) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x1 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →       x2 < (26 : ℕ) + x1.size →         x3 < (26 : ℕ) + x1.size →           (∀ x8 ∈ x1.gates, x2 ∉ x8.inputs ∧ x3 ∉ x8.inputs) →             have x9 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};             have x10 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x10 x11 : Fin (13 : ℕ)) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x10)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x11);             have x11 : Finset (Fin (13 : ℕ)) → List Bool := fun (x11 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 ∈ x11)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (∀ x13 ∈ x11, x13 - x12 ∉ x9);             have x12 : Finset (Fin (13 : ℕ)) → Prop := fun (x12 : Finset (Fin (13 : ℕ))) => x12.card = (4 : ℕ) ∧ ∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x12 | x14 - x13 ∈ x9}.card ≤ (2 : ℕ);             have x13 : ℕ → List Bool → Bool := fun (x13 : ℕ) (x14 : List Bool) => (x1.wires x14).getD x13 Bool.false;             (∀ (x14 x15 : Fin (13 : ℕ)), x14 - x15 ∈ x9 → x13 x2 (x10 x14 x15) = Bool.true ∨ x13 x3 (x10 x14 x15) = Bool.true) → (∀ (x15 : Finset (Fin (13 : ℕ))), x12 x15 → x13 x2 (x11 x15) = Bool.false ∧ x13 x3 (x11 x15) = Bool.false) → (∃ (x16 : Fin (13 : ℕ)) (x17 : Fin (13 : ℕ)), x16 - x17 ∈ x9 ∧ x13 x2 (x10 x16 x17) = Bool.true ∧ x13 x3 (x10 x16 x17) = Bool.false) → (∃ (x17 : Fin (13 : ℕ)) (x18 : Fin (13 : ℕ)), x17 - x18 ∈ x9 ∧ x13 x3 (x10 x17 x18) = Bool.true ∧ x13 x2 (x10 x17 x18) = Bool.false) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and → (63 : ℕ) ≤ x1.size := by
  intro C x2 x3 hMono hRB hx2Lt hx3Lt hDead x9 x10 x11 x12 x13 hCov hNeg hSep2 hSep3 hLast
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
  have hx11Len : ∀ (S : Finset (Fin (13 : ℕ))), (x11 S).length = (26 : ℕ) := by
    intro S
    dsimp only [x11]
    simp only [List.length_append, List.length_ofFn]
  have hArcP : ∀ (p : Fin (13 : ℕ)), x12 {p, p + (1 : Fin (13 : ℕ)), p + (4 : Fin (13 : ℕ)), p + (6 : Fin (13 : ℕ))} := by
    decide
  have hArcL : ∀ (l : Fin (13 : ℕ)),
      x12 {l - (2 : Fin (13 : ℕ)), l - (1 : Fin (13 : ℕ)), l + (2 : Fin (13 : ℕ)), l + (4 : Fin (13 : ℕ))} ∧
      ∀ q ∈ ({l - (2 : Fin (13 : ℕ)), l - (1 : Fin (13 : ℕ)), l + (2 : Fin (13 : ℕ)), l + (4 : Fin (13 : ℕ))} : Finset (Fin (13 : ℕ))), q - l ∉ x9 := by
    decide
  have hWireGe : ∀ (w : ℕ), (∀ (S : Finset (Fin (13 : ℕ))), x12 S → x13 w (x11 S) = Bool.false) → (26 : ℕ) ≤ w := by
    intro w hw
    by_contra hlt26
    have hlt26 : w < (26 : ℕ) := Nat.lt_of_not_ge hlt26
    by_cases hlt13 : w < (13 : ℕ)
    · let p : Fin (13 : ℕ) := ⟨w, hlt13⟩
      let S : Finset (Fin (13 : ℕ)) := {p, p + (1 : Fin (13 : ℕ)), p + (4 : Fin (13 : ℕ)), p + (6 : Fin (13 : ℕ))}
      have hF : (C.gates.foldl step (x11 S)).getD w false = false := hw S (hArcP p)
      rw [hPref C.gates (x11 S) w (by rw [hx11Len]; exact hlt26)] at hF
      dsimp only [x11] at hF
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hlt13)] at hF
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hF
      simp only [hlt13, ↓reduceDIte, Option.getD_some] at hF
      change decide (p ∈ S) = false at hF
      rw [decide_eq_true (Finset.mem_insert_self p _)] at hF
      exact Bool.noConfusion hF
    · let l : Fin (13 : ℕ) := ⟨w - (13 : ℕ), by omega⟩
      let S : Finset (Fin (13 : ℕ)) := {l - (2 : Fin (13 : ℕ)), l - (1 : Fin (13 : ℕ)), l + (2 : Fin (13 : ℕ)), l + (4 : Fin (13 : ℕ))}
      have hF : (C.gates.foldl step (x11 S)).getD w false = false := hw S (hArcL l).1
      rw [hPref C.gates (x11 S) w (by rw [hx11Len]; exact hlt26)] at hF
      dsimp only [x11] at hF
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_ofFn]; omega)] at hF
      rw [List.length_ofFn, List.getElem?_ofFn] at hF
      have hsub : w - (13 : ℕ) < (13 : ℕ) := by omega
      simp only [hsub, ↓reduceDIte, Option.getD_some] at hF
      change decide (∀ q ∈ S, q - l ∉ x9) = false at hF
      rw [decide_eq_true (hArcL l).2] at hF
      exact Bool.noConfusion hF
  have hx2Ge : (26 : ℕ) ≤ x2 := hWireGe x2 fun S hS => (hNeg S hS).1
  have hx3Ge : (26 : ℕ) ≤ x3 := hWireGe x3 fun S hS => (hNeg S hS).2
  have hx23Ne : x2 ≠ x3 := by
    intro heq
    rcases hSep2 with ⟨p, l, _, hT, hF⟩
    rw [heq] at hT
    rw [hT] at hF
    exact Bool.noConfusion hF
  have hkLt : x2 - (26 : ℕ) < C.gates.length := by
    change x2 < (26 : ℕ) + C.gates.length at hx2Lt
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C (x2 - (26 : ℕ)) = C.gates[x2 - (26 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases (hMono (C.gates[x2 - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt)).1 with hAnd | hOr
  · exact hX2And C x2 x3 hMono hRB hx2Ge ⟨hkLt, by rw [hga]; exact hAnd⟩ ⟨hx3Ge, hx3Lt⟩ hx23Ne hDead hCov hNeg hSep2 hSep3 hLast
  · exact hX2Or C x2 x3 hMono hRB hx2Ge ⟨hkLt, by rw [hga]; exact hOr⟩ ⟨hx3Ge, hx3Lt⟩ hx23Ne hDead hCov hNeg hSep2 hSep3 hLast
