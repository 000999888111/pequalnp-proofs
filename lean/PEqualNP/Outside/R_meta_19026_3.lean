import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_19026_3
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (26 : ℕ) ≤ x1.output ∧ x1.output + (1 : ℕ) = (26 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isAnd x1 (x1.output - (26 : ℕ)) →
        PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 →
        PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (2 : ℕ) →
        (64 : ℕ) ≤ x1.size)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (26 : ℕ) ≤ x1.output ∧ x1.output + (1 : ℕ) = (26 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isOr x1 (x1.output - (26 : ℕ)) →
        PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 →
        PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (2 : ℕ) →
        (64 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x1 → PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 → PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (2 : ℕ) → (64 : ℕ) ≤ x1.size := by
  intro C hMono hComp hDeg
  have hFoldLen : ∀ {α : Type} (f : List α → PEqualNP.CircuitLowerBounds.Gate → α)
      (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List α),
      (gs.foldl (fun ws g => ws ++ [f ws g]) s).length = s.length + gs.length := by
    intro α f gs
    induction gs using List.reverseRecOn with
    | nil => intro s; rw [List.foldl_nil, List.length_nil, Nat.add_zero]
    | append_singleton gs g ih =>
      intro s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, ih s]
      omega
  have hFoldPref : ∀ {α : Type} (f : List α → PEqualNP.CircuitLowerBounds.Gate → α) (d : α)
      (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List α) (i : ℕ),
      i < s.length → (gs.foldl (fun ws g => ws ++ [f ws g]) s).getD i d = s.getD i d := by
    intro α f d gs
    induction gs using List.reverseRecOn with
    | nil => intro s i _; rw [List.foldl_nil]
    | append_singleton gs g ih =>
      intro s i hi
      have hl := hFoldLen f gs s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih s i hi
  let stepB : List Bool → PEqualNP.CircuitLowerBounds.Gate → Bool :=
    fun ws g => g.op.eval (g.inputs.map fun i => ws.getD i false)
  have hInLen : ∀ (X Y : Finset (Fin (13 : ℕ))), (PEqualNP.GenericRejection.incidenceInput X Y).length = (26 : ℕ) := by
    intro X Y
    change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ X)) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ Y))).length = (26 : ℕ)
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
  have h00True : C.eval (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}) = true := by
    rw [hComp {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}]
    decide
  have hOutLt : C.output < (26 : ℕ) + C.size := by
    by_contra hge
    have hge : (26 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl (fun ws g => ws ++ [stepB ws g]) (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD C.output false = true := h00True
    have hl : (C.gates.foldl (fun ws g => ws ++ [stepB ws g]) (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).length = (26 : ℕ) + C.size := by
      rw [hFoldLen stepB, hInLen]
      rfl
    have hdf : (C.gates.foldl (fun ws g => ws ++ [stepB ws g]) (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : (26 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (26 : ℕ) := Nat.lt_of_not_ge hlt
    by_cases hlt13 : C.output < (13 : ℕ)
    · let a : Fin (13 : ℕ) := ⟨C.output, hlt13⟩
      have hF : C.eval (PEqualNP.GenericRejection.incidenceInput {a} (∅ : Finset (Fin (13 : ℕ)))) = false := by
        rw [hComp {a} (∅ : Finset (Fin (13 : ℕ)))]
        change decide (∃ p ∈ ({a} : Finset (Fin (13 : ℕ))), ∃ l ∈ (∅ : Finset (Fin (13 : ℕ))), p ∈ PEqualNP.HeptadCover.singerLines3 l) = false
        exact decide_eq_false (by rintro ⟨_, _, l, hl, _⟩; exact Finset.notMem_empty l hl)
      change (C.gates.foldl (fun ws g => ws ++ [stepB ws g]) (PEqualNP.GenericRejection.incidenceInput {a} (∅ : Finset (Fin (13 : ℕ))))).getD C.output false = false at hF
      rw [hFoldPref stepB false C.gates _ C.output (by rw [hInLen]; exact hlt)] at hF
      change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ ({a} : Finset (Fin (13 : ℕ))))) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ (∅ : Finset (Fin (13 : ℕ)))))).getD C.output false = false at hF
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hlt13)] at hF
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hF
      simp only [hlt13, ↓reduceDIte, Option.getD_some] at hF
      change decide (a ∈ ({a} : Finset (Fin (13 : ℕ)))) = false at hF
      rw [decide_eq_true (Finset.mem_singleton_self a)] at hF
      exact Bool.noConfusion hF
    · let b : Fin (13 : ℕ) := ⟨C.output - (13 : ℕ), by omega⟩
      have hF : C.eval (PEqualNP.GenericRejection.incidenceInput (∅ : Finset (Fin (13 : ℕ))) {b}) = false := by
        rw [hComp (∅ : Finset (Fin (13 : ℕ))) {b}]
        change decide (∃ p ∈ (∅ : Finset (Fin (13 : ℕ))), ∃ l ∈ ({b} : Finset (Fin (13 : ℕ))), p ∈ PEqualNP.HeptadCover.singerLines3 l) = false
        exact decide_eq_false (by rintro ⟨p, hp, _⟩; exact Finset.notMem_empty p hp)
      change (C.gates.foldl (fun ws g => ws ++ [stepB ws g]) (PEqualNP.GenericRejection.incidenceInput (∅ : Finset (Fin (13 : ℕ))) {b})).getD C.output false = false at hF
      rw [hFoldPref stepB false C.gates _ C.output (by rw [hInLen]; exact hlt)] at hF
      change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ (∅ : Finset (Fin (13 : ℕ))))) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ ({b} : Finset (Fin (13 : ℕ)))))).getD C.output false = false at hF
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_ofFn]; omega)] at hF
      rw [List.length_ofFn, List.getElem?_ofFn] at hF
      have hsub : C.output - (13 : ℕ) < (13 : ℕ) := by omega
      simp only [hsub, ↓reduceDIte, Option.getD_some] at hF
      change decide (b ∈ ({b} : Finset (Fin (13 : ℕ)))) = false at hF
      rw [decide_eq_true (Finset.mem_singleton_self b)] at hF
      exact Bool.noConfusion hF
  let k : ℕ := C.output - (26 : ℕ) + (1 : ℕ)
  have hkLe : k ≤ C.gates.length := by
    change C.output < (26 : ℕ) + C.gates.length at hOutLt
    dsimp only [k]
    omega
  let C' : PEqualNP.CircuitLowerBounds.Circuit := { gates := C.gates.take k, output := C.output }
  have hC'Len : C'.gates.length = k := by
    change (C.gates.take k).length = k
    rw [List.length_take]
    exact Nat.min_eq_left hkLe
  have hC'Mono : PEqualNP.MetaComplexity.Monotone2 C' :=
    fun g hg => hMono g (List.mem_of_mem_take hg)
  have hC'Comp : PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 C' := by
    intro X Y
    rw [← hComp X Y]
    change ((C.gates.take k).foldl (fun ws g => ws ++ [stepB ws g]) (PEqualNP.GenericRejection.incidenceInput X Y)).getD C.output false =
      (C.gates.foldl (fun ws g => ws ++ [stepB ws g]) (PEqualNP.GenericRejection.incidenceInput X Y)).getD C.output false
    have hl : ((C.gates.take k).foldl (fun ws g => ws ++ [stepB ws g]) (PEqualNP.GenericRejection.incidenceInput X Y)).length = (26 : ℕ) + k := by
      rw [hFoldLen stepB, hInLen, List.length_take, Nat.min_eq_left hkLe]
    have hR : C.gates.foldl (fun ws g => ws ++ [stepB ws g]) (PEqualNP.GenericRejection.incidenceInput X Y) =
        (C.gates.drop k).foldl (fun ws g => ws ++ [stepB ws g]) ((C.gates.take k).foldl (fun ws g => ws ++ [stepB ws g]) (PEqualNP.GenericRejection.incidenceInput X Y)) := by
      rw [← List.foldl_append, List.take_append_drop]
    rw [hR]
    exact (hFoldPref stepB false (C.gates.drop k) _ C.output (by rw [hl]; dsimp only [k]; omega)).symm
  have hC'Deg : PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) C' (2 : ℕ) := by
    let initN : List ℕ := (List.range (26 : ℕ)).map fun i => if i ∈ Finset.Ico (13 : ℕ) (26 : ℕ) then (1 : ℕ) else (0 : ℕ)
    have hInitLen : initN.length = (26 : ℕ) := by
      dsimp only [initN]
      rw [List.length_map, List.length_range]
    have hDegEq : C'.lineDeg (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) = C.lineDeg (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) := by
      change ((C.gates.take k).foldl (fun d g => d ++ [g.lineDegree d]) initN).getD C.output (0 : ℕ) =
        (C.gates.foldl (fun d g => d ++ [g.lineDegree d]) initN).getD C.output (0 : ℕ)
      have hl : ((C.gates.take k).foldl (fun d g => d ++ [g.lineDegree d]) initN).length = (26 : ℕ) + k := by
        rw [hFoldLen (fun d g => g.lineDegree d), hInitLen, List.length_take, Nat.min_eq_left hkLe]
      have hR : C.gates.foldl (fun d g => d ++ [g.lineDegree d]) initN =
          (C.gates.drop k).foldl (fun d g => d ++ [g.lineDegree d]) ((C.gates.take k).foldl (fun d g => d ++ [g.lineDegree d]) initN) := by
        rw [← List.foldl_append, List.take_append_drop]
      rw [hR]
      exact (hFoldPref (fun d g => g.lineDegree d) (0 : ℕ) (C.gates.drop k) _ C.output (by rw [hl]; dsimp only [k]; omega)).symm
    change C'.lineDeg (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) ≤ (2 : ℕ)
    rw [hDegEq]
    exact hDeg
  have hOutEq : C'.output + (1 : ℕ) = (26 : ℕ) + C'.size := by
    change C.output + (1 : ℕ) = (26 : ℕ) + C'.gates.length
    rw [hC'Len]
    dsimp only [k]
    omega
  have hkLt : C'.output - (26 : ℕ) < C'.gates.length := by
    change C.output - (26 : ℕ) < C'.gates.length
    rw [hC'Len]
    dsimp only [k]
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C' (C'.output - (26 : ℕ)) = C'.gates[C'.output - (26 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  have hSizeLe : C'.size ≤ C.size := by
    change C'.gates.length ≤ C.gates.length
    rw [hC'Len]
    exact hkLe
  have h64C' : (64 : ℕ) ≤ C'.size := by
    rcases (hC'Mono (C'.gates[C'.output - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt)).1 with hAnd | hOr
    · exact hOutAnd C' hC'Mono ⟨hOutGe, hOutEq⟩ ⟨hkLt, by rw [hga]; exact hAnd⟩ hC'Comp hC'Deg
    · exact hOutOr C' hC'Mono ⟨hOutGe, hOutEq⟩ ⟨hkLt, by rw [hga]; exact hOr⟩ hC'Comp hC'Deg
  exact le_trans h64C' hSizeLe
