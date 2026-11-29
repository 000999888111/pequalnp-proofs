import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18051_2
    (hOutAnd :
      have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x2 →
        (∀ x4 ∈ x2.gates, x4.inputs.Nodup) →
        (56 : ℕ) ≤ x2.size ∧ x2.size ≤ (64 : ℕ) →
        (26 : ℕ) ≤ x2.output ∧ PEqualNP.ReadTwo.isAnd x2 (x2.output - (26 : ℕ)) →
        have x6 : (Fin (26 : ℕ) → Bool) → ℕ → Bool := fun (x6 : Fin (26 : ℕ) → Bool) (x7 : ℕ) => (x2.wires (List.ofFn x6)).getD x7 Bool.false;
        (∀ (x7 : Fin (26 : ℕ) → Bool), x6 x7 x2.output = Bool.true ↔ ∃ (x8 : Fin (13 : ℕ)) (x9 : Fin (13 : ℕ)), x8 - x9 ∈ x1 ∧ x7 (Fin.castAdd (13 : ℕ) x8) = Bool.true ∧ x7 (Fin.natAdd (13 : ℕ) x9) = Bool.true) →
        (∀ (x8 x9 : Fin (13 : ℕ)), x8 - x9 ∈ x1 → ∃ x11 ⊆ Finset.range x2.size, (56 : ℕ) ≤ x11.card ∧ ∀ x12 ∈ x11, ∀ x14 < (26 : ℕ) + x12, ∃ (x16 : Fin (26 : ℕ) → Bool), x16 (Fin.castAdd (13 : ℕ) x8) = Bool.false ∧ x16 (Fin.natAdd (13 : ℕ) x9) = Bool.false ∧ x6 x16 x14 ≠ x6 x16 ((26 : ℕ) + x12)) →
        PEqualNP.ReadK.lineSingle x2 (26 : ℕ) (fun (x9 : ℕ) => Decidable.decide (x9 = (13 : ℕ))) (0 : ℕ) (13 : ℕ) = Bool.true ∨ PEqualNP.ReadK.lineSingle x2 (26 : ℕ) (fun (x9 : ℕ) => Decidable.decide (x9 = (0 : ℕ))) (13 : ℕ) (0 : ℕ) = Bool.true)
    (hOutOr :
      have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x2 →
        (∀ x4 ∈ x2.gates, x4.inputs.Nodup) →
        (56 : ℕ) ≤ x2.size ∧ x2.size ≤ (64 : ℕ) →
        (26 : ℕ) ≤ x2.output ∧ PEqualNP.ReadTwo.isOr x2 (x2.output - (26 : ℕ)) →
        have x6 : (Fin (26 : ℕ) → Bool) → ℕ → Bool := fun (x6 : Fin (26 : ℕ) → Bool) (x7 : ℕ) => (x2.wires (List.ofFn x6)).getD x7 Bool.false;
        (∀ (x7 : Fin (26 : ℕ) → Bool), x6 x7 x2.output = Bool.true ↔ ∃ (x8 : Fin (13 : ℕ)) (x9 : Fin (13 : ℕ)), x8 - x9 ∈ x1 ∧ x7 (Fin.castAdd (13 : ℕ) x8) = Bool.true ∧ x7 (Fin.natAdd (13 : ℕ) x9) = Bool.true) →
        (∀ (x8 x9 : Fin (13 : ℕ)), x8 - x9 ∈ x1 → ∃ x11 ⊆ Finset.range x2.size, (56 : ℕ) ≤ x11.card ∧ ∀ x12 ∈ x11, ∀ x14 < (26 : ℕ) + x12, ∃ (x16 : Fin (26 : ℕ) → Bool), x16 (Fin.castAdd (13 : ℕ) x8) = Bool.false ∧ x16 (Fin.natAdd (13 : ℕ) x9) = Bool.false ∧ x6 x16 x14 ≠ x6 x16 ((26 : ℕ) + x12)) →
        PEqualNP.ReadK.lineSingle x2 (26 : ℕ) (fun (x9 : ℕ) => Decidable.decide (x9 = (13 : ℕ))) (0 : ℕ) (13 : ℕ) = Bool.true ∨ PEqualNP.ReadK.lineSingle x2 (26 : ℕ) (fun (x9 : ℕ) => Decidable.decide (x9 = (0 : ℕ))) (13 : ℕ) (0 : ℕ) = Bool.true) :
    have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}; ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.TopForm.IsAO2 (26 : ℕ) x2 →     (∀ x4 ∈ x2.gates, x4.inputs.Nodup) →       x2.size ≤ (64 : ℕ) →         have x6 : (Fin (26 : ℕ) → Bool) → ℕ → Bool := fun (x6 : Fin (26 : ℕ) → Bool) (x7 : ℕ) => (x2.wires (List.ofFn x6)).getD x7 Bool.false;         (∀ (x7 : Fin (26 : ℕ) → Bool), x6 x7 x2.output = Bool.true ↔ ∃ (x8 : Fin (13 : ℕ)) (x9 : Fin (13 : ℕ)), x8 - x9 ∈ x1 ∧ x7 (Fin.castAdd (13 : ℕ) x8) = Bool.true ∧ x7 (Fin.natAdd (13 : ℕ) x9) = Bool.true) → (∀ (x8 x9 : Fin (13 : ℕ)), x8 - x9 ∈ x1 → ∃ x11 ⊆ Finset.range x2.size, (56 : ℕ) ≤ x11.card ∧ ∀ x12 ∈ x11, ∀ x14 < (26 : ℕ) + x12, ∃ (x16 : Fin (26 : ℕ) → Bool), x16 (Fin.castAdd (13 : ℕ) x8) = Bool.false ∧ x16 (Fin.natAdd (13 : ℕ) x9) = Bool.false ∧ x6 x16 x14 ≠ x6 x16 ((26 : ℕ) + x12)) → PEqualNP.ReadK.lineSingle x2 (26 : ℕ) (fun (x9 : ℕ) => Decidable.decide (x9 = (13 : ℕ))) (0 : ℕ) (13 : ℕ) = Bool.true ∨ PEqualNP.ReadK.lineSingle x2 (26 : ℕ) (fun (x9 : ℕ) => Decidable.decide (x9 = (0 : ℕ))) (13 : ℕ) (0 : ℕ) = Bool.true := by
  intro x1 C hAO2 hNodup hSz x6 hSpec h56
  have h00 : ((0 : Fin (13 : ℕ)) - (0 : Fin (13 : ℕ))) ∈ x1 := by
    change (0 : Fin (13 : ℕ)) - (0 : Fin (13 : ℕ)) ∈ ({(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))} : Finset (Fin (13 : ℕ)))
    decide
  have hGe56 : (56 : ℕ) ≤ C.size := by
    rcases h56 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)) h00 with ⟨S, hSub, hCard, _⟩
    have hLe : S.card ≤ (Finset.range C.size).card := Finset.card_le_card hSub
    rw [Finset.card_range] at hLe
    omega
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
  have hTrue : (C.wires (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).getD C.output false = true :=
    (hSpec (fun _ => true)).mpr ⟨(0 : Fin (13 : ℕ)), (0 : Fin (13 : ℕ)), h00, rfl, rfl⟩
  have hOutLt : C.output < (26 : ℕ) + C.size := by
    by_contra hge
    have hge : (26 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).getD C.output false = true := hTrue
    have hl : (C.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).length = (26 : ℕ) + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : (26 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (26 : ℕ) := Nat.lt_of_not_ge hlt
    let w0 : Fin (26 : ℕ) := ⟨C.output, hlt⟩
    let fS : Fin (26 : ℕ) → Bool := fun i => decide (i = w0)
    have hCfS : (C.wires (List.ofFn fS)).getD C.output false = false := by
      cases h : (C.wires (List.ofFn fS)).getD C.output false
      · rfl
      · rcases (hSpec fS).mp h with ⟨p, l, _, hp, hl⟩
        have hpw : Fin.castAdd (13 : ℕ) p = w0 := of_decide_eq_true hp
        have hlw : Fin.natAdd (13 : ℕ) l = w0 := of_decide_eq_true hl
        have hval : (↑(Fin.castAdd (13 : ℕ) p) : ℕ) = (↑(Fin.natAdd (13 : ℕ) l) : ℕ) :=
          congrArg Fin.val (hpw.trans hlw.symm)
        have hpl : (↑p : ℕ) = (13 : ℕ) + (↑l : ℕ) := hval
        omega
    have hev : (C.gates.foldl step (List.ofFn fS)).getD C.output false = false := hCfS
    rw [hPref C.gates (List.ofFn fS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  have hkLt : C.output - (26 : ℕ) < C.gates.length := by
    change C.output < (26 : ℕ) + C.gates.length at hOutLt
    omega
  have hgaOut : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (26 : ℕ)) = C.gates[C.output - (26 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases hAO2.1 (C.gates[C.output - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt) with hAnd | hOr
  · exact hOutAnd C hAO2 hNodup ⟨hGe56, hSz⟩ ⟨hOutGe, hkLt, by rw [hgaOut]; exact hAnd⟩ hSpec h56
  · exact hOutOr C hAO2 hNodup ⟨hGe56, hSz⟩ ⟨hOutGe, hkLt, by rw [hgaOut]; exact hOr⟩ hSpec h56
