import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8215_2
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (g1 g2 g3 : ℕ),
        have x2 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
        have x3 : ℕ → Prop := fun (x3 : ℕ) => x3 < x1.size ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x3).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.EdgeOwnership.gateVal (26 : ℕ) x1 x3 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (26 : ℕ)) (13 : Fin (26 : ℕ))) = Bool.true;
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 →
        (∀ x5 ∈ x1.gates, x5.inputs.Nodup) →
        (26 : ℕ) ≤ x1.output ∧ x1.output < (26 : ℕ) + x1.size →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.output - (26 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (∀ (x6 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x6) = Bool.true ↔ ∃ (x7 : Fin (13 : ℕ)) (x8 : Fin (13 : ℕ)), x7 - x8 ∈ x2 ∧ x6 (Fin.castAdd (13 : ℕ) x7) = Bool.true ∧ x6 (Fin.natAdd (13 : ℕ) x8) = Bool.true) →
        g1 < g2 ∧ g2 < g3 ∧ x3 g1 ∧ x3 g2 ∧ x3 g3 →
        (65 : ℕ) ≤ x1.size)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (g1 g2 g3 : ℕ),
        have x2 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
        have x3 : ℕ → Prop := fun (x3 : ℕ) => x3 < x1.size ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x3).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.EdgeOwnership.gateVal (26 : ℕ) x1 x3 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (26 : ℕ)) (13 : Fin (26 : ℕ))) = Bool.true;
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 →
        (∀ x5 ∈ x1.gates, x5.inputs.Nodup) →
        (26 : ℕ) ≤ x1.output ∧ x1.output < (26 : ℕ) + x1.size →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.output - (26 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or →
        (∀ (x6 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x6) = Bool.true ↔ ∃ (x7 : Fin (13 : ℕ)) (x8 : Fin (13 : ℕ)), x7 - x8 ∈ x2 ∧ x6 (Fin.castAdd (13 : ℕ) x7) = Bool.true ∧ x6 (Fin.natAdd (13 : ℕ) x8) = Bool.true) →
        g1 < g2 ∧ g2 < g3 ∧ x3 g1 ∧ x3 g2 ∧ x3 g3 →
        (65 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   have x2 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};   have x3 : ℕ → Prop := fun (x3 : ℕ) => x3 < x1.size ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x3).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.EdgeOwnership.gateVal (26 : ℕ) x1 x3 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (26 : ℕ)) (13 : Fin (26 : ℕ))) = Bool.true;   PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 → (∀ x5 ∈ x1.gates, x5.inputs.Nodup) → (∀ (x6 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x6) = Bool.true ↔ ∃ (x7 : Fin (13 : ℕ)) (x8 : Fin (13 : ℕ)), x7 - x8 ∈ x2 ∧ x6 (Fin.castAdd (13 : ℕ) x7) = Bool.true ∧ x6 (Fin.natAdd (13 : ℕ) x8) = Bool.true) → (∃ (x7 : ℕ) (x8 : ℕ) (x9 : ℕ), x7 ≠ x8 ∧ x7 ≠ x9 ∧ x8 ≠ x9 ∧ x3 x7 ∧ x3 x8 ∧ x3 x9) → (65 : ℕ) ≤ x1.size := by
  intro C x2 x3 hAO hNodup hSpec hEx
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
  let p013 : Fin 26 → Bool := PEqualNP.EdgeOwnership.pairInput (0 : Fin 26) (13 : Fin 26)
  have hC013 : C.eval (List.ofFn p013) = true :=
    (hSpec p013).mpr ⟨0, 0, by decide, by decide, by decide⟩
  have hOutLt : C.output < 26 + C.size := by
    by_contra hge
    have hge : 26 + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn p013)).getD C.output false = true := hC013
    have hl : (C.gates.foldl step (List.ofFn p013)).length = 26 + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn p013)).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : 26 ≤ C.output := by
    by_contra hlt
    have hlt : C.output < 26 := Nat.lt_of_not_ge hlt
    let w0 : Fin 26 := ⟨C.output, hlt⟩
    let fS : Fin 26 → Bool := fun i => decide (i = w0)
    have hCfS : C.eval (List.ofFn fS) = false := by
      cases h : C.eval (List.ofFn fS)
      · rfl
      · obtain ⟨p, l, _, hp, hl⟩ := (hSpec fS).mp h
        have hp' : Fin.castAdd 13 p = w0 := of_decide_eq_true hp
        have hl' : Fin.natAdd 13 l = w0 := of_decide_eq_true hl
        have hval := congrArg Fin.val (hp'.trans hl'.symm)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
    have hev : (C.gates.foldl step (List.ofFn fS)).getD C.output false = false := hCfS
    rw [hPref C.gates (List.ofFn fS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  have hSorted : ∃ g1 g2 g3 : ℕ, g1 < g2 ∧ g2 < g3 ∧ x3 g1 ∧ x3 g2 ∧ x3 g3 := by
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := hEx
    rcases Nat.lt_or_gt_of_ne hab with h1 | h1
    · rcases Nat.lt_or_gt_of_ne hbc with h2 | h2
      · exact ⟨a, b, c, h1, h2, ha, hb, hc⟩
      · rcases Nat.lt_or_gt_of_ne hac with h3 | h3
        · exact ⟨a, c, b, h3, h2, ha, hc, hb⟩
        · exact ⟨c, a, b, h3, h1, hc, ha, hb⟩
    · rcases Nat.lt_or_gt_of_ne hac with h2 | h2
      · exact ⟨b, a, c, h1, h2, hb, ha, hc⟩
      · rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
        · exact ⟨b, c, a, h3, h2, hb, hc, ha⟩
        · exact ⟨c, b, a, h3, h1, hc, hb, ha⟩
  obtain ⟨g1, g2, g3, h12, h23, hg1, hg2, hg3⟩ := hSorted
  have hk_lt : C.output - 26 < C.gates.length := by change C.output - 26 < C.size; omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - 26) = C.gates[C.output - 26]'hk_lt :=
    List.getD_eq_getElem _ _ hk_lt
  rcases hAO.1 (C.gates[C.output - 26]'hk_lt) (List.getElem_mem hk_lt) with hAnd | hOr
  · exact hOutAnd C g1 g2 g3 hAO hNodup ⟨hOutGe, hOutLt⟩ (by rw [hga]; exact hAnd) hSpec ⟨h12, h23, hg1, hg2, hg3⟩
  · exact hOutOr C g1 g2 g3 hAO hNodup ⟨hOutGe, hOutLt⟩ (by rw [hga]; exact hOr) hSpec ⟨h12, h23, hg1, hg2, hg3⟩
