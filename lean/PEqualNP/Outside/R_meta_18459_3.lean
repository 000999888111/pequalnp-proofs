import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18459_3
    (hMono :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),
        have x6 : (Fin x1 → Bool) → Bool := PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4;
        have x7 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate := fun (x7 : Fin x1) => List.filter (fun (x8 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x8.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x8.inputs).contains ↑x7) x5.gates;
        (∀ x8 ∉ x4, (x2.neighborSet x8).ncard = (3 : ℕ)) →
        (∀ (x9 : Fin x1) (x10 : x2.Walk x9 x9), x10.IsCycle → (7 : ℕ) ≤ x10.length) →
        (∀ (x10 x11 : Fin x1), x2.Adj x10 x11 → x10 ∉ x4) →
        (∃ (x11 : Fin x1) (x12 : Fin x1), x2.Adj x11 x12) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →
        PEqualNP.MetaComplexity.Monotone2 x5 →
        x1 ≤ x5.output ∧ x5.output < x1 + x5.size →
        PEqualNP.MetaComplexity.circuitFun x1 x5 = x6 →
        (∀ x15 ∉ x4, (2 : ℕ) ≤ (x7 x15).length ∧ (x7 x15).length ≤ (3 : ℕ) ∧ ((x7 x15).length = (3 : ℕ) → ∀ x18 ∈ x7 x15, x18.op = PEqualNP.CircuitLowerBounds.GateOp.or)) →
        (∃ x16 ∉ x4, (x7 x16).length = (2 : ℕ) ∧ ∀ (x17 : Fin x1), x2.Adj x16 x17 → (x7 x17).length = (2 : ℕ)) →
        ∃ x17 ∉ x4, ∃ (x18 : ℕ), x18 + (4 : ℕ) ≤ x5.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x19 : Fin x1 → Bool) => x6 (Function.update x19 x17 Bool.false)) x18)
    (hHasNot :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),
        have x6 : (Fin x1 → Bool) → Bool := PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4;
        have x7 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate := fun (x7 : Fin x1) => List.filter (fun (x8 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x8.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x8.inputs).contains ↑x7) x5.gates;
        (∀ x8 ∉ x4, (x2.neighborSet x8).ncard = (3 : ℕ)) →
        (∀ (x9 : Fin x1) (x10 : x2.Walk x9 x9), x10.IsCycle → (7 : ℕ) ≤ x10.length) →
        (∀ (x10 x11 : Fin x1), x2.Adj x10 x11 → x10 ∉ x4) →
        (∃ (x11 : Fin x1) (x12 : Fin x1), x2.Adj x11 x12) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →
        (∃ g ∈ x5.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
        x1 ≤ x5.output ∧ x5.output < x1 + x5.size →
        PEqualNP.MetaComplexity.circuitFun x1 x5 = x6 →
        (∀ x15 ∉ x4, (2 : ℕ) ≤ (x7 x15).length ∧ (x7 x15).length ≤ (3 : ℕ) ∧ ((x7 x15).length = (3 : ℕ) → ∀ x18 ∈ x7 x15, x18.op = PEqualNP.CircuitLowerBounds.GateOp.or)) →
        (∃ x16 ∉ x4, (x7 x16).length = (2 : ℕ) ∧ ∀ (x17 : Fin x1), x2.Adj x16 x17 → (x7 x17).length = (2 : ℕ)) →
        ∃ x17 ∉ x4, ∃ (x18 : ℕ), x18 + (4 : ℕ) ≤ x5.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x19 : Fin x1 → Bool) => x6 (Function.update x19 x17 Bool.false)) x18) :
    ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),   have x6 : (Fin x1 → Bool) → Bool := PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4;   have x7 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate := fun (x7 : Fin x1) => List.filter (fun (x8 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x8.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x8.inputs).contains ↑x7) x5.gates;   (∀ x8 ∉ x4, (x2.neighborSet x8).ncard = (3 : ℕ)) → (∀ (x9 : Fin x1) (x10 : x2.Walk x9 x9), x10.IsCycle → (7 : ℕ) ≤ x10.length) → (∀ (x10 x11 : Fin x1), x2.Adj x10 x11 → x10 ∉ x4) → (∃ (x11 : Fin x1) (x12 : Fin x1), x2.Adj x11 x12) → PEqualNP.MetaComplexity.FanInTwo x5 → PEqualNP.MetaComplexity.circuitFun x1 x5 = x6 → (∀ (x14 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 x6 x14 → x5.size ≤ x14) → (∀ x15 ∉ x4, (2 : ℕ) ≤ (x7 x15).length ∧ (x7 x15).length ≤ (3 : ℕ) ∧ ((x7 x15).length = (3 : ℕ) → ∀ x18 ∈ x7 x15, x18.op = PEqualNP.CircuitLowerBounds.GateOp.or)) → (∃ x16 ∉ x4, (x7 x16).length = (2 : ℕ) ∧ ∀ (x17 : Fin x1), x2.Adj x16 x17 → (x7 x17).length = (2 : ℕ)) → ∃ x17 ∉ x4, ∃ (x18 : ℕ), x18 + (4 : ℕ) ≤ x5.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x19 : Fin x1 → Bool) => x6 (Function.update x19 x17 Bool.false)) x18 := by
  intro n G _ A C x6 x7 hDeg hGirth hNoA hEdge hFan hFun hMinS hAllDeg hEx2
  obtain ⟨u, v, huv⟩ := hEdge
  have hMinC : PEqualNP.MetaComplexity.IsMinimalCircuit n C := by
    refine ⟨hFan, ?_⟩
    intro D hDF2 hDFun
    exact hMinS D.size ⟨D, hDF2, le_rfl, fun x => congrFun (hDFun.trans hFun) x⟩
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
  let xuv : Fin n → Bool := fun i => decide (i = u ∨ i = v)
  have hGuv : x6 xuv = true := by
    change (decide (∃ a ∈ A, xuv a = true) ||
      decide (∃ p q, G.Adj p q ∧ xuv p = true ∧ xuv q = true)) = true
    have hR : decide (∃ p q, G.Adj p q ∧ xuv p = true ∧ xuv q = true) = true :=
      decide_eq_true ⟨u, v, huv, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩
    rw [hR, Bool.or_true]
  have hCuv : C.eval (List.ofFn xuv) = true := (congrFun hFun xuv).trans hGuv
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
    · have huNotA : u ∉ A := hNoA u v huv
      have hvNotA : v ∉ A := hNoA v u huv.symm
      have hwNeU : w0 ≠ u := fun h => huNotA (h ▸ hwA)
      have hwNeV : w0 ≠ v := fun h => hvNotA (h ▸ hwA)
      have hev : (C.gates.foldl step (List.ofFn xuv)).getD C.output false = true := hCuv
      rw [hPref C.gates (List.ofFn xuv) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = u ∨ w0 = v) = true at hev
      rcases of_decide_eq_true hev with h1 | h2
      · exact hwNeU h1
      · exact hwNeV h2
    · let xS : Fin n → Bool := fun i => decide (i = w0)
      have hGS : x6 xS = false := by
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
      have hCS : C.eval (List.ofFn xS) = false := (congrFun hFun xS).trans hGS
      have hev : (C.gates.foldl step (List.ofFn xS)).getD C.output false = false := hCS
      rw [hPref C.gates (List.ofFn xS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = w0) = false at hev
      rw [decide_eq_true rfl] at hev
      exact Bool.noConfusion hev
  rcases Classical.em (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) with hNot | hNoNot
  · exact @hHasNot n G _ A C hDeg hGirth hNoA ⟨u, v, huv⟩ hMinC hNot ⟨hOutGe, hOutLt⟩ hFun hAllDeg hEx2
  · have hM2 : PEqualNP.MetaComplexity.Monotone2 C := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hFan g hg
      refine ⟨?_, hlen⟩
      rcases hop with hAnd | hOr | hN
      · exact Or.inl hAnd
      · exact Or.inr hOr
      · exact False.elim (hNoNot ⟨g, hg, hN⟩)
    exact @hMono n G _ A C hDeg hGirth hNoA ⟨u, v, huv⟩ hMinC hM2 ⟨hOutGe, hOutLt⟩ hFun hAllDeg hEx2
