import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_7917_1
    (hOutAnd :
      let x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ));
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x2 →
        x2.size ≤ (63 : ℕ) →
        (26 : ℕ) ≤ x2.output ∧ PEqualNP.ReadTwo.isAnd x2 (x2.output - (26 : ℕ)) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x2 (1 : ℕ) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x2 (1 : ℕ) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x2 (2 : ℕ) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x2 (2 : ℕ) →
        (∀ (x9 x10 : Fin (13 : ℕ)), x1 x9 x10 → (PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 fun (x12 : Fin (26 : ℕ)) => Decidable.decide (x12 = Fin.castAdd (13 : ℕ) x9 ∨ x12 = Fin.natAdd (13 : ℕ) x10)) = Bool.true) →
        ∃ (x10 : Finset (Fin (13 : ℕ))) (x11 : Finset (Fin (13 : ℕ))), (∀ x12 ∈ x10, ∀ x14 ∈ x11, ¬x1 x12 x14) ∧ (∀ (x12 : Fin (13 : ℕ)), {x13 ∈ x10 | x1 x13 x12}.card ≤ (2 : ℕ)) ∧ (∀ (x12 : Fin (13 : ℕ)), {x13 ∈ x11 | x1 x12 x13}.card ≤ (2 : ℕ)) ∧ ∀ (x12 : Fin (26 : ℕ) → Bool), (∀ x13 ∈ x10, x12 (Fin.castAdd (13 : ℕ) x13) = Bool.true) → (∀ x14 ∈ x11, x12 (Fin.natAdd (13 : ℕ) x14) = Bool.true) → PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 x12 = Bool.true)
    (hOutOr :
      let x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ));
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x2 →
        x2.size ≤ (63 : ℕ) →
        (26 : ℕ) ≤ x2.output ∧ PEqualNP.ReadTwo.isOr x2 (x2.output - (26 : ℕ)) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x2 (1 : ℕ) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x2 (1 : ℕ) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x2 (2 : ℕ) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x2 (2 : ℕ) →
        (∀ (x9 x10 : Fin (13 : ℕ)), x1 x9 x10 → (PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 fun (x12 : Fin (26 : ℕ)) => Decidable.decide (x12 = Fin.castAdd (13 : ℕ) x9 ∨ x12 = Fin.natAdd (13 : ℕ) x10)) = Bool.true) →
        ∃ (x10 : Finset (Fin (13 : ℕ))) (x11 : Finset (Fin (13 : ℕ))), (∀ x12 ∈ x10, ∀ x14 ∈ x11, ¬x1 x12 x14) ∧ (∀ (x12 : Fin (13 : ℕ)), {x13 ∈ x10 | x1 x13 x12}.card ≤ (2 : ℕ)) ∧ (∀ (x12 : Fin (13 : ℕ)), {x13 ∈ x11 | x1 x12 x13}.card ≤ (2 : ℕ)) ∧ ∀ (x12 : Fin (26 : ℕ) → Bool), (∀ x13 ∈ x10, x12 (Fin.castAdd (13 : ℕ) x13) = Bool.true) → (∀ x14 ∈ x11, x12 (Fin.natAdd (13 : ℕ) x14) = Bool.true) → PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 x12 = Bool.true) :
    (let x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ)); ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x2 → x2.size ≤ (63 : ℕ) → ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x2 (1 : ℕ) → ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x2 (1 : ℕ) → ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x2 (2 : ℕ) → ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x2 (2 : ℕ) → (∀ (x9 x10 : Fin (13 : ℕ)), x1 x9 x10 → (PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 fun (x12 : Fin (26 : ℕ)) => Decidable.decide (x12 = Fin.castAdd (13 : ℕ) x9 ∨ x12 = Fin.natAdd (13 : ℕ) x10)) = Bool.true) → ∃ (x10 : Finset (Fin (13 : ℕ))) (x11 : Finset (Fin (13 : ℕ))), (∀ x12 ∈ x10, ∀ x14 ∈ x11, ¬x1 x12 x14) ∧ (∀ (x12 : Fin (13 : ℕ)), {x13 ∈ x10 | x1 x13 x12}.card ≤ (2 : ℕ)) ∧ (∀ (x12 : Fin (13 : ℕ)), {x13 ∈ x11 | x1 x12 x13}.card ≤ (2 : ℕ)) ∧ ∀ (x12 : Fin (26 : ℕ) → Bool), (∀ x13 ∈ x10, x12 (Fin.castAdd (13 : ℕ) x13) = Bool.true) → (∀ x14 ∈ x11, x12 (Fin.natAdd (13 : ℕ) x14) = Bool.true) → PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 x12 = Bool.true) := by
  intro x1 C hMono hSz hd1 hd2 hd3 hd4 hPos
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
  rcases Nat.lt_or_ge C.output (26 : ℕ) with hOutLt26 | hOutGe26
  · rcases Nat.lt_or_ge C.output (13 : ℕ) with hlo | hhi
    · let p0 : Fin (13 : ℕ) := ⟨C.output, hlo⟩
      refine ⟨{p0}, ∅, fun _ _ _ hb => False.elim (Finset.notMem_empty _ hb), ?_, ?_, ?_⟩
      · intro l
        exact Nat.le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_singleton]; omega)
      · intro p
        simp only [Finset.filter_empty, Finset.card_empty]
        omega
      · intro f hf _
        change (C.gates.foldl step (List.ofFn f)).getD C.output false = true
        rw [hPref C.gates (List.ofFn f) C.output (by rw [List.length_ofFn]; exact hOutLt26)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [hOutLt26, ↓reduceDIte, Option.getD_some]
        have hEqIdx : (⟨C.output, hOutLt26⟩ : Fin (26 : ℕ)) = Fin.castAdd (13 : ℕ) p0 := Fin.ext rfl
        rw [hEqIdx]
        exact hf p0 (Finset.mem_singleton.mpr rfl)
    · let l0 : Fin (13 : ℕ) := ⟨C.output - (13 : ℕ), by omega⟩
      refine ⟨∅, {l0}, fun _ ha => False.elim (Finset.notMem_empty _ ha), ?_, ?_, ?_⟩
      · intro l
        simp only [Finset.filter_empty, Finset.card_empty]
        omega
      · intro p
        exact Nat.le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_singleton]; omega)
      · intro f _ hf
        change (C.gates.foldl step (List.ofFn f)).getD C.output false = true
        rw [hPref C.gates (List.ofFn f) C.output (by rw [List.length_ofFn]; exact hOutLt26)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [hOutLt26, ↓reduceDIte, Option.getD_some]
        have hEqIdx : (⟨C.output, hOutLt26⟩ : Fin (26 : ℕ)) = Fin.natAdd (13 : ℕ) l0 :=
          Fin.ext (by change C.output = (13 : ℕ) + (C.output - (13 : ℕ)); omega)
        rw [hEqIdx]
        exact hf l0 (Finset.mem_singleton.mpr rfl)
  · have hTrue : PEqualNP.MetaComplexity.circuitFun (26 : ℕ) C (fun (x12 : Fin (26 : ℕ)) => Decidable.decide (x12 = Fin.castAdd (13 : ℕ) (0 : Fin (13 : ℕ)) ∨ x12 = Fin.natAdd (13 : ℕ) (0 : Fin (13 : ℕ)))) = true :=
      hPos (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)) (Or.inl rfl)
    have hOutLt : C.output < (26 : ℕ) + C.size := by
      by_contra hge
      have hge : (26 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
      let f00 : Fin (26 : ℕ) → Bool := fun x12 => Decidable.decide (x12 = Fin.castAdd (13 : ℕ) (0 : Fin (13 : ℕ)) ∨ x12 = Fin.natAdd (13 : ℕ) (0 : Fin (13 : ℕ)))
      have hev : (C.gates.foldl step (List.ofFn f00)).getD C.output false = true := hTrue
      have hl : (C.gates.foldl step (List.ofFn f00)).length = (26 : ℕ) + C.size := by
        rw [hLen, List.length_ofFn]
        rfl
      have hdf : (C.gates.foldl step (List.ofFn f00)).getD C.output false = false :=
        List.getD_eq_default _ _ (by omega)
      rw [hdf] at hev
      exact Bool.noConfusion hev
    have hkLt : C.output - (26 : ℕ) < C.gates.length := by
      change C.output < (26 : ℕ) + C.gates.length at hOutLt
      omega
    have hgaOut : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (26 : ℕ)) = C.gates[C.output - (26 : ℕ)]'hkLt :=
      List.getD_eq_getElem _ _ hkLt
    rcases (hMono (C.gates[C.output - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt)).1 with hAnd | hOr
    · exact hOutAnd C hMono hSz ⟨hOutGe26, hkLt, by rw [hgaOut]; exact hAnd⟩ hd1 hd2 hd3 hd4 hPos
    · exact hOutOr C hMono hSz ⟨hOutGe26, hkLt, by rw [hgaOut]; exact hOr⟩ hd1 hd2 hd3 hd4 hPos
