import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18498_3
    (hMono :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (C : PEqualNP.CircuitLowerBounds.Circuit),
        (∀ x5 ∉ x4, (x2.neighborSet x5).ncard = (3 : ℕ)) →
        (∀ (x6 : Fin x1) (x7 : x2.Walk x6 x6), x7.IsCycle → (7 : ℕ) ≤ x7.length) →
        (∀ (x7 x8 : Fin x1), x2.Adj x7 x8 → x7 ∉ x4) →
        (∃ (x8 : Fin x1) (x9 : Fin x1), x2.Adj x8 x9) →
        PEqualNP.MetaComplexity.Monotone2 C →
        x1 ≤ C.output ∧ C.output < x1 + C.size →
        PEqualNP.MetaComplexity.circuitFun x1 C = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →
        ∃ x11 ⊆ x4ᶜ, (∀ (x12 x13 : Fin x1), x2.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) ∧ x4.card + x2.edgeFinset.card + x11.card ≤ C.size + (1 : ℕ))
    (hHasNot :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (C : PEqualNP.CircuitLowerBounds.Circuit),
        (∀ x5 ∉ x4, (x2.neighborSet x5).ncard = (3 : ℕ)) →
        (∀ (x6 : Fin x1) (x7 : x2.Walk x6 x6), x7.IsCycle → (7 : ℕ) ≤ x7.length) →
        (∀ (x7 x8 : Fin x1), x2.Adj x7 x8 → x7 ∉ x4) →
        (∃ (x8 : Fin x1) (x9 : Fin x1), x2.Adj x8 x9) →
        PEqualNP.MetaComplexity.FanInTwo C →
        (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
        x1 ≤ C.output ∧ C.output < x1 + C.size →
        PEqualNP.MetaComplexity.circuitFun x1 C = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →
        ∃ x11 ⊆ x4ᶜ, (∀ (x12 x13 : Fin x1), x2.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) ∧ x4.card + x2.edgeFinset.card + x11.card ≤ C.size + (1 : ℕ)) :
    ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)), (∀ x5 ∉ x4, (x2.neighborSet x5).ncard = (3 : ℕ)) → (∀ (x6 : Fin x1) (x7 : x2.Walk x6 x6), x7.IsCycle → (7 : ℕ) ≤ x7.length) → (∀ (x7 x8 : Fin x1), x2.Adj x7 x8 → x7 ∉ x4) → (∃ (x8 : Fin x1) (x9 : Fin x1), x2.Adj x8 x9) → ∀ (x9 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 (PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4) x9 → ∃ x11 ⊆ x4ᶜ, (∀ (x12 x13 : Fin x1), x2.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) ∧ x4.card + x2.edgeFinset.card + x11.card ≤ x9 + (1 : ℕ) := by
  intro n G _ A hDeg hGirth hNoA hExEdge s hHCS
  obtain ⟨C, hF2, hSzLe, hEval⟩ := hHCS
  have hFun : PEqualNP.MetaComplexity.circuitFun n C = PEqualNP.MetaComplexity.NestedCover.graphFun G A := funext hEval
  obtain ⟨u0, v1, huv⟩ := hExEdge
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
  have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (v : List Bool),
      (gs.foldl step v).length = v.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro v; simp
    | append_singleton gs g ih =>
      intro v
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step, List.length_append, List.length_singleton]
      rw [ih v]
      omega
  have hPref : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (v : List Bool) (i : ℕ),
      i < v.length → (gs.foldl step v).getD i false = v.getD i false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro v i _; rfl
    | append_singleton gs g ih =>
      intro v i hi
      have hl : (gs.foldl step v).length = v.length + gs.length := hLen gs v
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step v) ++ [_]).getD i false = v.getD i false
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih v i hi
  let xuv : Fin n → Bool := fun i => decide (i = u0 ∨ i = v1)
  have hGuv : PEqualNP.MetaComplexity.NestedCover.graphFun G A xuv = true := by
    change (decide (∃ a ∈ A, xuv a = true) ||
      decide (∃ p q, G.Adj p q ∧ xuv p = true ∧ xuv q = true)) = true
    have hR : decide (∃ p q, G.Adj p q ∧ xuv p = true ∧ xuv q = true) = true :=
      decide_eq_true ⟨u0, v1, huv, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩
    rw [hR, Bool.or_true]
  have hCuv : C.eval (List.ofFn xuv) = true := (hEval xuv).trans hGuv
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
    · have huNotA : u0 ∉ A := hNoA u0 v1 huv
      have hvNotA : v1 ∉ A := hNoA v1 u0 huv.symm
      have hwNeU : w0 ≠ u0 := fun h => huNotA (h ▸ hwA)
      have hwNeV : w0 ≠ v1 := fun h => hvNotA (h ▸ hwA)
      have hev : (C.gates.foldl step (List.ofFn xuv)).getD C.output false = true := hCuv
      rw [hPref C.gates (List.ofFn xuv) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = u0 ∨ w0 = v1) = true at hev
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
      have hCS : C.eval (List.ofFn xS) = false := (hEval xS).trans hGS
      have hev : (C.gates.foldl step (List.ofFn xS)).getD C.output false = false := hCS
      rw [hPref C.gates (List.ofFn xS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = w0) = false at hev
      rw [decide_eq_true rfl] at hev
      exact Bool.noConfusion hev
  have hLift : ∀ (res : ∃ x11 ⊆ Aᶜ, (∀ (x12 x13 : Fin n), G.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) ∧ A.card + G.edgeFinset.card + x11.card ≤ C.size + 1),
      ∃ x11 ⊆ Aᶜ, (∀ (x12 x13 : Fin n), G.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) ∧ A.card + G.edgeFinset.card + x11.card ≤ s + 1 := by
    rintro ⟨K, hKsub, hKcov, hKbnd⟩
    exact ⟨K, hKsub, hKcov, by omega⟩
  rcases Classical.em (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) with hNot | hNoNot
  · exact hLift (@hHasNot n G _ A C hDeg hGirth hNoA ⟨u0, v1, huv⟩ hF2 hNot ⟨hOutGe, hOutLt⟩ hFun)
  · have hM2 : PEqualNP.MetaComplexity.Monotone2 C := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hF2 g hg
      refine ⟨?_, hlen⟩
      rcases hop with hAnd | hOr | hN
      · exact Or.inl hAnd
      · exact Or.inr hOr
      · exact False.elim (hNoNot ⟨g, hg, hN⟩)
    exact hLift (@hMono n G _ A C hDeg hGirth hNoA ⟨u0, v1, huv⟩ hM2 ⟨hOutGe, hOutLt⟩ hFun)
