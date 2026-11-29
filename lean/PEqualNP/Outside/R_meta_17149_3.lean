import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17149_3
    (hOutAnd :
      have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
      have x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x2 x3 : Fin (13 : ℕ)) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x2)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x3);
      have x3 : Finset (Fin (13 : ℕ)) → List Bool := fun (x3 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 ∈ x3)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (∀ x5 ∈ x3, x5 - x4 ∉ x1);
      have x4 : Finset (Fin (13 : ℕ)) → Prop := fun (x4 : Finset (Fin (13 : ℕ))) => x4.card = (4 : ℕ) ∧ ∀ (x5 : Fin (13 : ℕ)), {x6 ∈ x4 | x6 - x5 ∈ x1}.card ≤ (2 : ℕ);
      ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 : Fin (13 : ℕ)) (x7 : Bool),
        PEqualNP.MetaComplexity.Monotone2 x5 →
        (27 : ℕ) ≤ x5.output ∧ x5.output + (1 : ℕ) = (27 : ℕ) + x5.size →
        PEqualNP.ReadTwo.isAnd x5 (x5.output - (27 : ℕ)) →
        (∀ (x9 : Fin x5.gates.length), ∀ x10 ∈ (x5.gates.get x9).inputs, x10 < (27 : ℕ) + ↑x9) →
        (∀ (x10 x11 : Fin (13 : ℕ)), x10 - x11 ∈ x1 → x10 ≠ (0 : Fin (13 : ℕ)) ∨ x11 ≠ x6 → x5.eval (x2 x10 x11 ++ [x7]) = Bool.true) →
        (∀ (x11 : Finset (Fin (13 : ℕ))), x4 x11 → x5.eval (x3 x11 ++ [x7]) = Bool.false) →
        (∃ (x12 : ℕ) (x13 : PEqualNP.CircuitLowerBounds.Gate), x5.gates[x12]? = Option.some x13 ∧ x13.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
        (63 : ℕ) ≤ x5.size)
    (hOutOr :
      have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
      have x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x2 x3 : Fin (13 : ℕ)) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x2)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x3);
      have x3 : Finset (Fin (13 : ℕ)) → List Bool := fun (x3 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 ∈ x3)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (∀ x5 ∈ x3, x5 - x4 ∉ x1);
      have x4 : Finset (Fin (13 : ℕ)) → Prop := fun (x4 : Finset (Fin (13 : ℕ))) => x4.card = (4 : ℕ) ∧ ∀ (x5 : Fin (13 : ℕ)), {x6 ∈ x4 | x6 - x5 ∈ x1}.card ≤ (2 : ℕ);
      ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 : Fin (13 : ℕ)) (x7 : Bool),
        PEqualNP.MetaComplexity.Monotone2 x5 →
        (27 : ℕ) ≤ x5.output ∧ x5.output + (1 : ℕ) = (27 : ℕ) + x5.size →
        PEqualNP.ReadTwo.isOr x5 (x5.output - (27 : ℕ)) →
        (∀ (x9 : Fin x5.gates.length), ∀ x10 ∈ (x5.gates.get x9).inputs, x10 < (27 : ℕ) + ↑x9) →
        (∀ (x10 x11 : Fin (13 : ℕ)), x10 - x11 ∈ x1 → x10 ≠ (0 : Fin (13 : ℕ)) ∨ x11 ≠ x6 → x5.eval (x2 x10 x11 ++ [x7]) = Bool.true) →
        (∀ (x11 : Finset (Fin (13 : ℕ))), x4 x11 → x5.eval (x3 x11 ++ [x7]) = Bool.false) →
        (63 : ℕ) ≤ x5.size) :
    have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}; have x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x2 x3 : Fin (13 : ℕ)) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x2)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x3); have x3 : Finset (Fin (13 : ℕ)) → List Bool := fun (x3 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 ∈ x3)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (∀ x5 ∈ x3, x5 - x4 ∉ x1); have x4 : Finset (Fin (13 : ℕ)) → Prop := fun (x4 : Finset (Fin (13 : ℕ))) => x4.card = (4 : ℕ) ∧ ∀ (x5 : Fin (13 : ℕ)), {x6 ∈ x4 | x6 - x5 ∈ x1}.card ≤ (2 : ℕ); ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 : Fin (13 : ℕ)) (x7 : Bool), PEqualNP.MetaComplexity.Monotone2 x5 → (∀ (x9 : Fin x5.gates.length), ∀ x10 ∈ (x5.gates.get x9).inputs, x10 < (27 : ℕ) + ↑x9) → (∀ (x10 x11 : Fin (13 : ℕ)), x10 - x11 ∈ x1 → x10 ≠ (0 : Fin (13 : ℕ)) ∨ x11 ≠ x6 → x5.eval (x2 x10 x11 ++ [x7]) = Bool.true) → (∀ (x11 : Finset (Fin (13 : ℕ))), x4 x11 → x5.eval (x3 x11 ++ [x7]) = Bool.false) → (∃ (x12 : ℕ) (x13 : PEqualNP.CircuitLowerBounds.Gate), x5.gates[x12]? = Option.some x13 ∧ x13.op = PEqualNP.CircuitLowerBounds.GateOp.or) → (63 : ℕ) ≤ x5.size := by
  intro x1 x2 x3 x4 C x6 x7 hMono hBounds hInc hQuad _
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
  have hx2Len : ∀ a b : Fin (13 : ℕ), (x2 a b).length = (26 : ℕ) := fun a b => by
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
  have hx3Len : ∀ S : Finset (Fin (13 : ℕ)), (x3 S).length = (26 : ℕ) := fun S => by
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
  let Q0 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (4 : Fin (13 : ℕ)), (6 : Fin (13 : ℕ))}
  have hQ0 : x4 Q0 := by decide
  have hInc1 : C.eval (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) ++ [x7]) = Bool.true :=
    hInc (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) (by decide) (Or.inl (by decide))
  have hInc2 : C.eval (x2 (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ)) ++ [x7]) = Bool.true :=
    hInc (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ)) (by decide) (Or.inl (by decide))
  have hNegQ : C.eval (x3 Q0 ++ [x7]) = Bool.false := hQuad Q0 hQ0
  have hDisj : ∀ w : Fin (26 : ℕ),
      !(((List.ofFn fun (i : Fin (13 : ℕ)) => Decidable.decide (i = (1 : Fin (13 : ℕ)))) ++
          List.ofFn fun (i : Fin (13 : ℕ)) => Decidable.decide (i = (1 : Fin (13 : ℕ)))).getD w.val Bool.false &&
        ((List.ofFn fun (i : Fin (13 : ℕ)) => Decidable.decide (i = (2 : Fin (13 : ℕ)))) ++
          List.ofFn fun (i : Fin (13 : ℕ)) => Decidable.decide (i = (2 : Fin (13 : ℕ)))).getD w.val Bool.false) = Bool.true := by
    decide
  have hOutLt : C.output < (27 : ℕ) + C.size := by
    by_contra hGe
    have hGe' : (27 : ℕ) + C.gates.length ≤ C.output := by
      change ¬ C.output < (27 : ℕ) + C.gates.length at hGe
      omega
    have hL : (C.gates.foldl step (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) ++ [x7])).length = (27 : ℕ) + C.gates.length := by
      rw [hLen, List.length_append, hx2Len, List.length_singleton]
    have hEv : C.eval (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) ++ [x7]) = Bool.false := by
      change (C.gates.foldl step (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) ++ [x7])).getD C.output false = false
      exact List.getD_eq_default _ _ (by omega)
    rw [hEv] at hInc1
    exact Bool.noConfusion hInc1
  have hOutGe : (27 : ℕ) ≤ C.output := by
    by_contra hLt
    have hLt27 : C.output < (27 : ℕ) := Nat.lt_of_not_ge hLt
    by_cases hEq26 : C.output = (26 : ℕ)
    · have h1 : (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) ++ [x7]).getD (26 : ℕ) false = Bool.true := by
        have hP := hPref C.gates (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) ++ [x7]) (26 : ℕ)
          (by rw [List.length_append, hx2Len, List.length_singleton]; omega)
        rw [← hP, ← hEq26]
        exact hInc1
      have hQ : (x3 Q0 ++ [x7]).getD (26 : ℕ) false = Bool.false := by
        have hP := hPref C.gates (x3 Q0 ++ [x7]) (26 : ℕ)
          (by rw [List.length_append, hx3Len, List.length_singleton]; omega)
        rw [← hP, ← hEq26]
        exact hNegQ
      rw [List.getD_append_right _ _ _ _ (by rw [hx2Len])] at h1
      rw [hx2Len] at h1
      rw [List.getD_append_right _ _ _ _ (by rw [hx3Len])] at hQ
      rw [hx3Len] at hQ
      have hx7T : x7 = Bool.true := h1
      have hx7F : x7 = Bool.false := hQ
      rw [hx7T] at hx7F
      exact Bool.noConfusion hx7F
    · have hLt26 : C.output < (26 : ℕ) := by omega
      have h1 : (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ))).getD C.output false = Bool.true := by
        have hP := hPref C.gates (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) ++ [x7]) C.output
          (by rw [List.length_append, hx2Len, List.length_singleton]; omega)
        have hA : (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) ++ [x7]).getD C.output false =
            (x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ))).getD C.output false :=
          List.getD_append _ _ _ _ (by rw [hx2Len]; exact hLt26)
        rw [← hA, ← hP]
        exact hInc1
      have h2 : (x2 (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ))).getD C.output false = Bool.true := by
        have hP := hPref C.gates (x2 (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ)) ++ [x7]) C.output
          (by rw [List.length_append, hx2Len, List.length_singleton]; omega)
        have hA : (x2 (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ)) ++ [x7]).getD C.output false =
            (x2 (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ))).getD C.output false :=
          List.getD_append _ _ _ _ (by rw [hx2Len]; exact hLt26)
        rw [← hA, ← hP]
        exact hInc2
      have hd := hDisj ⟨C.output, hLt26⟩
      change !((x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ))).getD C.output Bool.false &&
        (x2 (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ))).getD C.output Bool.false) = Bool.true at hd
      rw [h1, h2] at hd
      exact Bool.noConfusion hd
  let k : ℕ := C.output - (27 : ℕ) + (1 : ℕ)
  have hkLe : k ≤ C.gates.length := by
    change C.output < (27 : ℕ) + C.gates.length at hOutLt
    dsimp only [k]
    omega
  let C' : PEqualNP.CircuitLowerBounds.Circuit := { gates := C.gates.take k, output := C.output }
  have hC'Len : C'.gates.length = k := by
    change (C.gates.take k).length = k
    rw [List.length_take]
    exact Nat.min_eq_left hkLe
  have hC'SizeLe : C'.size ≤ C.size := by
    change C'.gates.length ≤ C.gates.length
    rw [hC'Len]
    exact hkLe
  have hC'Out : (27 : ℕ) ≤ C'.output ∧ C'.output + (1 : ℕ) = (27 : ℕ) + C'.size := by
    change (27 : ℕ) ≤ C.output ∧ C.output + (1 : ℕ) = (27 : ℕ) + C'.gates.length
    rw [hC'Len]
    dsimp only [k]
    omega
  have hMono' : PEqualNP.MetaComplexity.Monotone2 C' := by
    intro g hg
    exact hMono g (List.mem_of_mem_take hg)
  have hBounds' : ∀ (i : Fin C'.gates.length), ∀ w ∈ (C'.gates.get i).inputs, w < (27 : ℕ) + ↑i := by
    intro i w hw
    have hiLt : i.val < C.gates.length := lt_of_lt_of_le (by rw [← hC'Len]; exact i.isLt) hkLe
    have hGet : C'.gates.get i = C.gates.get ⟨i.val, hiLt⟩ := by
      change (C.gates.take k)[i.val]'i.isLt = C.gates[i.val]'hiLt
      exact List.getElem_take
    rw [hGet] at hw
    exact hBounds ⟨i.val, hiLt⟩ w hw
  have hEvalEq : ∀ (inp : List Bool), inp.length = (27 : ℕ) → C'.eval inp = C.eval inp := by
    intro inp hInpLen
    change (C'.gates.foldl step inp).getD C.output false = (C.gates.foldl step inp).getD C.output false
    have hSplit : C.gates = C'.gates ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
    conv_rhs => rw [hSplit, List.foldl_append]
    have hPrefLen : (C'.gates.foldl step inp).length = (27 : ℕ) + k := by
      rw [hLen, hInpLen, hC'Len]
    have hOutIn : C.output < (C'.gates.foldl step inp).length := by
      rw [hPrefLen]
      dsimp only [k]
      omega
    exact (hPref (C.gates.drop k) (C'.gates.foldl step inp) C.output hOutIn).symm
  have hInc' : ∀ (a b : Fin (13 : ℕ)), a - b ∈ x1 → a ≠ (0 : Fin (13 : ℕ)) ∨ b ≠ x6 →
      C'.eval (x2 a b ++ [x7]) = Bool.true := by
    intro a b hab hne
    rw [hEvalEq _ (by rw [List.length_append, hx2Len, List.length_singleton])]
    exact hInc a b hab hne
  have hQuad' : ∀ (S : Finset (Fin (13 : ℕ))), x4 S → C'.eval (x3 S ++ [x7]) = Bool.false := by
    intro S hS
    rw [hEvalEq _ (by rw [List.length_append, hx3Len, List.length_singleton])]
    exact hQuad S hS
  have hkOutLt : C'.output - (27 : ℕ) < C'.gates.length := by
    change C.output - (27 : ℕ) < C'.gates.length
    rw [hC'Len]
    dsimp only [k]
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C' (C'.output - (27 : ℕ)) = C'.gates[C'.output - (27 : ℕ)]'hkOutLt :=
    List.getD_eq_getElem _ _ hkOutLt
  rcases (hMono' (C'.gates[C'.output - (27 : ℕ)]'hkOutLt) (List.getElem_mem hkOutLt)).1 with hAnd | hOr
  · have hHasOr' : ∃ (idx : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate),
        C'.gates[idx]? = Option.some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or := by
      by_contra hNoOr
      have hAllAnd : ∀ g ∈ C'.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and := by
        intro g hg
        rcases (hMono' g hg).1 with hA | hO
        · exact hA
        · rcases List.mem_iff_get.mp hg with ⟨idx, hidx⟩
          refine False.elim (hNoOr ⟨idx.val, g, ?_, hO⟩)
          rw [List.getElem?_eq_getElem idx.isLt]
          exact congrArg Option.some hidx
      let s1 : List Bool := x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) ++ [x7]
      let s2 : List Bool := x2 (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ)) ++ [x7]
      let sQ : List Bool := x3 Q0 ++ [x7]
      have hs1L : s1.length = (27 : ℕ) := by dsimp only [s1]; rw [List.length_append, hx2Len, List.length_singleton]
      have hs2L : s2.length = (27 : ℕ) := by dsimp only [s2]; rw [List.length_append, hx2Len, List.length_singleton]
      have hsQL : sQ.length = (27 : ℕ) := by dsimp only [sQ]; rw [List.length_append, hx3Len, List.length_singleton]
      have hAndInv : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
          (∀ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
          ∀ (w : ℕ),
            (gs.foldl step s1).getD w false = true →
            (gs.foldl step s2).getD w false = true →
            (gs.foldl step sQ).getD w false = true := by
        intro gs
        induction gs using List.reverseRecOn with
        | nil =>
          intro _ w h1 h2
          rw [List.foldl_nil] at h1 h2 ⊢
          by_cases hwGe : (27 : ℕ) ≤ w
          · have hDef : s1.getD w false = false := List.getD_eq_default _ _ (by rw [hs1L]; omega)
            rw [hDef] at h1
            exact Bool.noConfusion h1
          · by_cases hw26 : w = (26 : ℕ)
            · subst hw26
              dsimp only [s1, sQ] at h1 ⊢
              rw [List.getD_append_right _ _ _ _ (by rw [hx2Len]), hx2Len] at h1
              rw [List.getD_append_right _ _ _ _ (by rw [hx3Len]), hx3Len]
              exact h1
            · have hw26Lt : w < (26 : ℕ) := by omega
              dsimp only [s1, s2] at h1 h2
              rw [List.getD_append _ _ _ _ (by rw [hx2Len]; exact hw26Lt)] at h1
              rw [List.getD_append _ _ _ _ (by rw [hx2Len]; exact hw26Lt)] at h2
              have hd := hDisj ⟨w, hw26Lt⟩
              change !((x2 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ))).getD w Bool.false &&
                (x2 (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ))).getD w Bool.false) = Bool.true at hd
              rw [h1, h2] at hd
              exact Bool.noConfusion hd
        | append_singleton gs g ih =>
          intro hAll w h1 h2
          have hAllGs : ∀ u ∈ gs, u.op = PEqualNP.CircuitLowerBounds.GateOp.and :=
            fun u hu => hAll u (List.mem_append_left [g] hu)
          have hgOp : g.op = PEqualNP.CircuitLowerBounds.GateOp.and :=
            hAll g (List.mem_append_right gs (List.mem_singleton_self g))
          have hl1 : (gs.foldl step s1).length = (27 : ℕ) + gs.length := by rw [hLen, hs1L]
          have hl2 : (gs.foldl step s2).length = (27 : ℕ) + gs.length := by rw [hLen, hs2L]
          have hlQ : (gs.foldl step sQ).length = (27 : ℕ) + gs.length := by rw [hLen, hsQL]
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h1 h2 ⊢
          by_cases hwLt : w < (27 : ℕ) + gs.length
          · change ((gs.foldl step s1) ++ [_]).getD w false = true at h1
            change ((gs.foldl step s2) ++ [_]).getD w false = true at h2
            change ((gs.foldl step sQ) ++ [_]).getD w false = true
            rw [List.getD_append _ _ _ _ (by omega)] at h1
            rw [List.getD_append _ _ _ _ (by omega)] at h2
            rw [List.getD_append _ _ _ _ (by omega)]
            exact ih hAllGs w h1 h2
          · by_cases hwEq : w = (27 : ℕ) + gs.length
            · subst hwEq
              change ((gs.foldl step s1) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s1).getD i false)]).getD ((27 : ℕ) + gs.length) false = true at h1
              change ((gs.foldl step s2) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s2).getD i false)]).getD ((27 : ℕ) + gs.length) false = true at h2
              change ((gs.foldl step sQ) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step sQ).getD i false)]).getD ((27 : ℕ) + gs.length) false = true
              rw [List.getD_append_right _ _ _ _ (by omega), hl1, Nat.sub_self] at h1
              rw [List.getD_append_right _ _ _ _ (by omega), hl2, Nat.sub_self] at h2
              rw [List.getD_append_right _ _ _ _ (by omega), hlQ, Nat.sub_self]
              rw [hgOp] at h1 h2 ⊢
              change (g.inputs.map fun i => (gs.foldl step s1).getD i false).all id = true at h1
              change (g.inputs.map fun i => (gs.foldl step s2).getD i false).all id = true at h2
              change (g.inputs.map fun i => (gs.foldl step sQ).getD i false).all id = true
              rw [List.all_eq_true] at h1 h2 ⊢
              intro b hb
              rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
              exact ih hAllGs i
                (h1 _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
                (h2 _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
            · have hDef : ((gs.foldl step s1) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s1).getD i false)]).getD w false = false :=
                List.getD_eq_default _ _ (by rw [List.length_append, hl1, List.length_singleton]; omega)
              change ((gs.foldl step s1) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s1).getD i false)]).getD w false = true at h1
              rw [hDef] at h1
              exact Bool.noConfusion h1
      have hQT : C'.eval sQ = Bool.true :=
        hAndInv C'.gates hAllAnd C'.output
          (hInc' (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) (by decide) (Or.inl (by decide)))
          (hInc' (2 : Fin (13 : ℕ)) (2 : Fin (13 : ℕ)) (by decide) (Or.inl (by decide)))
      have hQF : C'.eval sQ = Bool.false := hQuad' Q0 hQ0
      rw [hQT] at hQF
      exact Bool.noConfusion hQF
    exact Nat.le_trans (hOutAnd C' x6 x7 hMono' hC'Out ⟨hkOutLt, by rw [hga]; exact hAnd⟩ hBounds' hInc' hQuad' hHasOr') hC'SizeLe
  · exact Nat.le_trans (hOutOr C' x6 x7 hMono' hC'Out ⟨hkOutLt, by rw [hga]; exact hOr⟩ hBounds' hInc' hQuad') hC'SizeLe
