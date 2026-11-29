import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17875_4
    (hOutAnd :
      let x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => ↑(x1 - x2) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)];
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        (63 : ℕ) ≤ x2.size →
        x2.size ≤ (64 : ℕ) →
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x2 →
        ((26 : ℕ) ≤ x2.output ∧ PEqualNP.ReadTwo.isAnd x2 (x2.output - (26 : ℕ))) →
        (∀ x6 ∈ x2.gates, x6.inputs.Nodup) →
        PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 = PEqualNP.ReadTwo.fpl (13 : ℕ) x1 →
        have x8 : ℕ → ℕ → Bool := fun (x8 x9 : ℕ) => PEqualNP.ReadK.lineSingle x2 (26 : ℕ) (fun (x10 : ℕ) => Decidable.decide (x10 = x9)) x8 x9;
        x8 (0 : ℕ) (13 : ℕ) = Bool.false →
        x8 (13 : ℕ) (0 : ℕ) = Bool.false →
        have x11 : Finset ℕ → ℕ → Bool := fun (x11 : Finset ℕ) => PEqualNP.ReadTwo.wval x2 (PEqualNP.ReadTwo.indW (26 : ℕ) x11);
        have x12 : ℕ → Bool := x11 {(0 : ℕ), (13 : ℕ)};
        have x13 : ℕ → PEqualNP.CircuitLowerBounds.Gate := fun (x13 : ℕ) => PEqualNP.MetaComplexity.NestedCover.gateAt x2 (x13 - (26 : ℕ));
        have x14 : ℕ → ℕ → Prop := fun (x14 x15 : ℕ) =>
          have x16 : PEqualNP.CircuitLowerBounds.Gate := x13 x15;
          have x17 : ℕ := x16.inputs.getD (0 : ℕ) (0 : ℕ);
          (26 : ℕ) ≤ x15 ∧ x14 ∈ x16.inputs ∧ (x16.op.eval [Bool.false, Bool.true] = Bool.false ∨ x14 = if x12 x17 = Bool.true then x17 else x16.inputs.getD (1 : ℕ) (0 : ℕ));
        have x15 : ℕ → ℕ → Prop := Relation.ReflTransGen x14;
        have x16 : ℕ → ℕ → Prop := fun (x16 x17 : ℕ) => (26 : ℕ) ≤ x17 ∧ x15 x17 x2.output ∧ PEqualNP.ReadTwo.isAnd x2 (x17 - (26 : ℕ)) ∧ ∀ x18 ∈ (x13 x17).inputs, x12 x18 = Bool.true ∧ x11 {x16} x18 = Bool.false;
        ∀ (x17 x18 : ℕ), x16 (0 : ℕ) x17 → x16 (13 : ℕ) x18 → x11 {(13 : ℕ)} x17 = Bool.true → x11 {(0 : ℕ)} x18 = Bool.true → (∃ (x23 : ℕ), x23 ≠ x17 ∧ x15 x17 x23 ∧ x14 x23 x18) → False)
    (hOutOr :
      let x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => ↑(x1 - x2) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)];
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        (63 : ℕ) ≤ x2.size →
        x2.size ≤ (64 : ℕ) →
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x2 →
        ((26 : ℕ) ≤ x2.output ∧ PEqualNP.ReadTwo.isOr x2 (x2.output - (26 : ℕ))) →
        (∀ x6 ∈ x2.gates, x6.inputs.Nodup) →
        PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 = PEqualNP.ReadTwo.fpl (13 : ℕ) x1 →
        have x8 : ℕ → ℕ → Bool := fun (x8 x9 : ℕ) => PEqualNP.ReadK.lineSingle x2 (26 : ℕ) (fun (x10 : ℕ) => Decidable.decide (x10 = x9)) x8 x9;
        x8 (0 : ℕ) (13 : ℕ) = Bool.false →
        x8 (13 : ℕ) (0 : ℕ) = Bool.false →
        have x11 : Finset ℕ → ℕ → Bool := fun (x11 : Finset ℕ) => PEqualNP.ReadTwo.wval x2 (PEqualNP.ReadTwo.indW (26 : ℕ) x11);
        have x12 : ℕ → Bool := x11 {(0 : ℕ), (13 : ℕ)};
        have x13 : ℕ → PEqualNP.CircuitLowerBounds.Gate := fun (x13 : ℕ) => PEqualNP.MetaComplexity.NestedCover.gateAt x2 (x13 - (26 : ℕ));
        have x14 : ℕ → ℕ → Prop := fun (x14 x15 : ℕ) =>
          have x16 : PEqualNP.CircuitLowerBounds.Gate := x13 x15;
          have x17 : ℕ := x16.inputs.getD (0 : ℕ) (0 : ℕ);
          (26 : ℕ) ≤ x15 ∧ x14 ∈ x16.inputs ∧ (x16.op.eval [Bool.false, Bool.true] = Bool.false ∨ x14 = if x12 x17 = Bool.true then x17 else x16.inputs.getD (1 : ℕ) (0 : ℕ));
        have x15 : ℕ → ℕ → Prop := Relation.ReflTransGen x14;
        have x16 : ℕ → ℕ → Prop := fun (x16 x17 : ℕ) => (26 : ℕ) ≤ x17 ∧ x15 x17 x2.output ∧ PEqualNP.ReadTwo.isAnd x2 (x17 - (26 : ℕ)) ∧ ∀ x18 ∈ (x13 x17).inputs, x12 x18 = Bool.true ∧ x11 {x16} x18 = Bool.false;
        ∀ (x17 x18 : ℕ), x16 (0 : ℕ) x17 → x16 (13 : ℕ) x18 → x11 {(13 : ℕ)} x17 = Bool.true → x11 {(0 : ℕ)} x18 = Bool.true → (∃ (x23 : ℕ), x23 ≠ x17 ∧ x15 x17 x23 ∧ x14 x23 x18) → False) :
    let x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => ↑(x1 - x2) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]; ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),   (63 : ℕ) ≤ x2.size →     x2.size ≤ (64 : ℕ) →       PEqualNP.TopForm.IsAO2 (26 : ℕ) x2 →         (∀ x6 ∈ x2.gates, x6.inputs.Nodup) →           PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 = PEqualNP.ReadTwo.fpl (13 : ℕ) x1 →             have x8 : ℕ → ℕ → Bool := fun (x8 x9 : ℕ) => PEqualNP.ReadK.lineSingle x2 (26 : ℕ) (fun (x10 : ℕ) => Decidable.decide (x10 = x9)) x8 x9;             x8 (0 : ℕ) (13 : ℕ) = Bool.false →               x8 (13 : ℕ) (0 : ℕ) = Bool.false →                 have x11 : Finset ℕ → ℕ → Bool := fun (x11 : Finset ℕ) => PEqualNP.ReadTwo.wval x2 (PEqualNP.ReadTwo.indW (26 : ℕ) x11);                 have x12 : ℕ → Bool := x11 {(0 : ℕ), (13 : ℕ)};                 have x13 : ℕ → PEqualNP.CircuitLowerBounds.Gate := fun (x13 : ℕ) => PEqualNP.MetaComplexity.NestedCover.gateAt x2 (x13 - (26 : ℕ));                 have x14 : ℕ → ℕ → Prop := fun (x14 x15 : ℕ) =>                   have x16 : PEqualNP.CircuitLowerBounds.Gate := x13 x15;                   have x17 : ℕ := x16.inputs.getD (0 : ℕ) (0 : ℕ);                   (26 : ℕ) ≤ x15 ∧ x14 ∈ x16.inputs ∧ (x16.op.eval [Bool.false, Bool.true] = Bool.false ∨ x14 = if x12 x17 = Bool.true then x17 else x16.inputs.getD (1 : ℕ) (0 : ℕ));                 have x15 : ℕ → ℕ → Prop := Relation.ReflTransGen x14;                 have x16 : ℕ → ℕ → Prop := fun (x16 x17 : ℕ) => (26 : ℕ) ≤ x17 ∧ x15 x17 x2.output ∧ PEqualNP.ReadTwo.isAnd x2 (x17 - (26 : ℕ)) ∧ ∀ x18 ∈ (x13 x17).inputs, x12 x18 = Bool.true ∧ x11 {x16} x18 = Bool.false;                 ∀ (x17 x18 : ℕ), x16 (0 : ℕ) x17 → x16 (13 : ℕ) x18 → x11 {(13 : ℕ)} x17 = Bool.true → x11 {(0 : ℕ)} x18 = Bool.true → (∃ (x23 : ℕ), x23 ≠ x17 ∧ x15 x17 x23 ∧ x14 x23 x18) → False := by
  intro x1 C h63 h64 hAO hNodup hFun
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
  let f00 : Fin (26 : ℕ) → Bool := fun i => decide (i = Fin.castAdd (13 : ℕ) (0 : Fin (13 : ℕ)) ∨ i = Fin.natAdd (13 : ℕ) (0 : Fin (13 : ℕ)))
  have hF00 : PEqualNP.ReadTwo.fpl (13 : ℕ) x1 f00 = true := by
    change decide _ = true
    exact decide_eq_true ⟨(0 : Fin (13 : ℕ)), (0 : Fin (13 : ℕ)), by decide, by decide, by decide⟩
  have hCf00 : C.eval (List.ofFn f00) = true := (congrFun hFun f00).trans hF00
  have hOutLt : C.output < (26 : ℕ) + C.size := by
    by_contra hge
    have hge : (26 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn f00)).getD C.output false = true := hCf00
    have hl : (C.gates.foldl step (List.ofFn f00)).length = (26 : ℕ) + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn f00)).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : (26 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (26 : ℕ) := Nat.lt_of_not_ge hlt
    let w0 : Fin (26 : ℕ) := ⟨C.output, hlt⟩
    let fS : Fin (26 : ℕ) → Bool := fun i => decide (i = w0)
    have hFS : PEqualNP.ReadTwo.fpl (13 : ℕ) x1 fS = false := by
      change decide _ = false
      exact decide_eq_false (fun h => by
        rcases h with ⟨p, l, _, hp, hl⟩
        have hp' : Fin.castAdd (13 : ℕ) p = w0 := of_decide_eq_true hp
        have hl' : Fin.natAdd (13 : ℕ) l = w0 := of_decide_eq_true hl
        have hval := congrArg Fin.val (hp'.trans hl'.symm)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega)
    have hCfS : C.eval (List.ofFn fS) = false := (congrFun hFun fS).trans hFS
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
  rcases hAO.1 (C.gates[C.output - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt) with hAnd | hOr
  · exact hOutAnd C h63 h64 hAO ⟨hOutGe, hkLt, by rw [hgaOut]; exact hAnd⟩ hNodup hFun
  · exact hOutOr C h63 h64 hAO ⟨hOutGe, hkLt, by rw [hgaOut]; exact hOr⟩ hNodup hFun
