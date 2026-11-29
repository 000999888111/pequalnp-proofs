import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_9006_2
    (hMono :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit) (v0 : Fin x1),
        (∀ x6 ∉ x4, (x2.neighborSet x6).ncard = (3 : ℕ)) →
        (∀ (x7 : Fin x1) (x8 : x2.Walk x7 x7), x8.IsCycle → (7 : ℕ) ≤ x8.length) →
        (∀ (x8 x9 : Fin x1), x2.Adj x8 x9 → x8 ∉ x4) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →
        PEqualNP.MetaComplexity.Monotone2 x5 →
        x1 ≤ x5.output ∧ x5.output < x1 + x5.size →
        PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →
        have x11 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate := fun (x11 : Fin x1) => List.filter (fun (x12 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x12.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x12.inputs).contains ↑x11) x5.gates;
        (∀ x12 ∉ x4, (2 : ℕ) ≤ (x11 x12).length ∧ ((x11 x12).length = (2 : ℕ) → ∀ x15 ∈ x11 x12, x15.op = PEqualNP.CircuitLowerBounds.GateOp.or)) →
        (v0 ∉ x4 ∧ (x11 v0).length = (2 : ℕ)) →
        (∀ (x14 x15 x16 : Fin x1), x14 ∉ x4 → x15 ∉ x4 → x16 ∉ x4 → x14 ≠ x15 → x14 ≠ x16 → (x11 x14).length = (2 : ℕ) → (∀ x23 ∈ x11 x14, x23.inputs.Perm [↑x14, ↑x15] ∨ x23.inputs.Perm [↑x14, ↑x16]) → x2.Adj x15 x16) →
        ∃ (x15 : Finset (Fin x1)), (∀ (x16 x17 : Fin x1), x2.Adj x16 x17 → x16 ∈ x15 ∨ x17 ∈ x15) ∧ x4.card + x2.edgeSet.ncard + x15.card ≤ x5.size + (1 : ℕ))
    (hHasNot :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit) (v0 : Fin x1),
        (∀ x6 ∉ x4, (x2.neighborSet x6).ncard = (3 : ℕ)) →
        (∀ (x7 : Fin x1) (x8 : x2.Walk x7 x7), x8.IsCycle → (7 : ℕ) ≤ x8.length) →
        (∀ (x8 x9 : Fin x1), x2.Adj x8 x9 → x8 ∉ x4) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →
        (∃ g ∈ x5.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
        x1 ≤ x5.output ∧ x5.output < x1 + x5.size →
        PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →
        have x11 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate := fun (x11 : Fin x1) => List.filter (fun (x12 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x12.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x12.inputs).contains ↑x11) x5.gates;
        (∀ x12 ∉ x4, (2 : ℕ) ≤ (x11 x12).length ∧ ((x11 x12).length = (2 : ℕ) → ∀ x15 ∈ x11 x12, x15.op = PEqualNP.CircuitLowerBounds.GateOp.or)) →
        (v0 ∉ x4 ∧ (x11 v0).length = (2 : ℕ)) →
        (∀ (x14 x15 x16 : Fin x1), x14 ∉ x4 → x15 ∉ x4 → x16 ∉ x4 → x14 ≠ x15 → x14 ≠ x16 → (x11 x14).length = (2 : ℕ) → (∀ x23 ∈ x11 x14, x23.inputs.Perm [↑x14, ↑x15] ∨ x23.inputs.Perm [↑x14, ↑x16]) → x2.Adj x15 x16) →
        ∃ (x15 : Finset (Fin x1)), (∀ (x16 x17 : Fin x1), x2.Adj x16 x17 → x16 ∈ x15 ∨ x17 ∈ x15) ∧ x4.card + x2.edgeSet.ncard + x15.card ≤ x5.size + (1 : ℕ)) :
    ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),   (∀ x6 ∉ x4, (x2.neighborSet x6).ncard = (3 : ℕ)) →     (∀ (x7 : Fin x1) (x8 : x2.Walk x7 x7), x8.IsCycle → (7 : ℕ) ≤ x8.length) →       (∀ (x8 x9 : Fin x1), x2.Adj x8 x9 → x8 ∉ x4) →         PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →           PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →             have x11 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate := fun (x11 : Fin x1) => List.filter (fun (x12 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x12.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x12.inputs).contains ↑x11) x5.gates;             (∀ x12 ∉ x4, (2 : ℕ) ≤ (x11 x12).length ∧ ((x11 x12).length = (2 : ℕ) → ∀ x15 ∈ x11 x12, x15.op = PEqualNP.CircuitLowerBounds.GateOp.or)) → (∃ x13 ∉ x4, (x11 x13).length = (2 : ℕ)) → (∀ (x14 x15 x16 : Fin x1), x14 ∉ x4 → x15 ∉ x4 → x16 ∉ x4 → x14 ≠ x15 → x14 ≠ x16 → (x11 x14).length = (2 : ℕ) → (∀ x23 ∈ x11 x14, x23.inputs.Perm [↑x14, ↑x15] ∨ x23.inputs.Perm [↑x14, ↑x16]) → x2.Adj x15 x16) → ∃ (x15 : Finset (Fin x1)), (∀ (x16 x17 : Fin x1), x2.Adj x16 x17 → x16 ∈ x15 ∨ x17 ∈ x15) ∧ x4.card + x2.edgeSet.ncard + x15.card ≤ x5.size + (1 : ℕ) := by
  intro n G _ A C hDeg hGirth hNoA hMin hFun x11 hAllDeg hEx2 hPairAdj
  obtain ⟨v0, hv0NotA, hv0Eq2⟩ := hEx2
  have hNbrNe : (G.neighborSet v0).Nonempty := by
    have hnc := hDeg v0 hv0NotA
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨v1, hv01⟩ := hNbrNe
  have huv : G.Adj v0 v1 := hv01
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
  let xuv : Fin n → Bool := fun i => decide (i = v0 ∨ i = v1)
  have hGuv : PEqualNP.MetaComplexity.NestedCover.graphFun G A xuv = true := by
    change (decide (∃ a ∈ A, xuv a = true) ||
      decide (∃ p q, G.Adj p q ∧ xuv p = true ∧ xuv q = true)) = true
    have hR : decide (∃ p q, G.Adj p q ∧ xuv p = true ∧ xuv q = true) = true :=
      decide_eq_true ⟨v0, v1, huv, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩
    rw [hR, Bool.or_true]
  have hCuv : C.eval (List.ofFn xuv) = true := by
    have h := congrFun hFun xuv
    rw [hGuv] at h
    exact h
  have hOutLt : C.output < n + C.size := by
    by_contra hge
    have hge : n + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn xuv)).getD C.output false = true := hCuv
    have hl : (C.gates.foldl step (List.ofFn xuv)).length = n + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn xuv)).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : n ≤ C.output := by
    by_contra hlt
    have hlt : C.output < n := Nat.lt_of_not_ge hlt
    let w0 : Fin n := ⟨C.output, hlt⟩
    by_cases hwA : w0 ∈ A
    · have hv1NotA : v1 ∉ A := hNoA v1 v0 huv.symm
      have hwNeU : w0 ≠ v0 := fun h => hv0NotA (h ▸ hwA)
      have hwNeV : w0 ≠ v1 := fun h => hv1NotA (h ▸ hwA)
      have hev : (C.gates.foldl step (List.ofFn xuv)).getD C.output false = true := hCuv
      rw [hPref C.gates (List.ofFn xuv) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = v0 ∨ w0 = v1) = true at hev
      rcases of_decide_eq_true hev with h1 | h2
      · exact hwNeU h1
      · exact hwNeV h2
    · let xS : Fin n → Bool := fun i => decide (i = w0)
      have hGS : PEqualNP.MetaComplexity.NestedCover.graphFun G A xS = false := by
        change (decide (∃ a ∈ A, xS a = true) ||
          decide (∃ p q, G.Adj p q ∧ xS p = true ∧ xS q = true)) = false
        have hL : decide (∃ a ∈ A, xS a = true) = false :=
          decide_eq_false (by
            rintro ⟨a, haA, hxa⟩
            have haw : a = w0 := of_decide_eq_true hxa
            exact hwA (haw ▸ haA))
        have hR : decide (∃ p q, G.Adj p q ∧ xS p = true ∧ xS q = true) = false :=
          decide_eq_false (by
            rintro ⟨p, q, hpq, hxp, hxq⟩
            have hpw : p = w0 := of_decide_eq_true hxp
            have hqw : q = w0 := of_decide_eq_true hxq
            rw [hpw, hqw] at hpq
            exact G.ne_of_adj hpq rfl)
        rw [hL, hR]
        rfl
      have hCS : C.eval (List.ofFn xS) = false := by
        have h := congrFun hFun xS
        rw [hGS] at h
        exact h
      have hev : (C.gates.foldl step (List.ofFn xS)).getD C.output false = false := hCS
      rw [hPref C.gates (List.ofFn xS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = w0) = false at hev
      rw [decide_eq_true rfl] at hev
      exact Bool.noConfusion hev
  rcases Classical.em (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) with hNot | hNoNot
  · exact @hHasNot n G _ A C v0 hDeg hGirth hNoA hMin hNot ⟨hOutGe, hOutLt⟩ hFun hAllDeg ⟨hv0NotA, hv0Eq2⟩ hPairAdj
  · have hM2 : PEqualNP.MetaComplexity.Monotone2 C := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hMin.1 g hg
      refine ⟨?_, hlen⟩
      rcases hop with hAnd | hOr | hN
      · exact Or.inl hAnd
      · exact Or.inr hOr
      · exact False.elim (hNoNot ⟨g, hg, hN⟩)
    exact @hMono n G _ A C v0 hDeg hGirth hNoA hMin hM2 ⟨hOutGe, hOutLt⟩ hFun hAllDeg ⟨hv0NotA, hv0Eq2⟩ hPairAdj
