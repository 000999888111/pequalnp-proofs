import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8111_1
    (hMono :
      ∀ (x1 x2 : ℕ) (x3 x4 : SimpleGraph (Fin x1)) (x5 : Fin x1) (x6 : PEqualNP.CircuitLowerBounds.Circuit) (x7 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate) (v0 : Fin x1) (g1 g2 : PEqualNP.CircuitLowerBounds.Gate),
        (∀ (x8 : Fin x1), (x3.neighborSet x8).ncard = (0 : ℕ) ∨ (x3.neighborSet x8).ncard = (3 : ℕ)) →
        (x3.neighborSet x5).ncard = (3 : ℕ) →
        (∀ (x10 : Fin x1) (x11 : x3.Walk x10 x10), x11.IsCycle → (7 : ℕ) ≤ x11.length) →
        x4 = x3.deleteIncidenceSet x5 →
        (∀ (x12 : Finset (Fin x1)), (∀ (x13 x14 : Fin x1), x4.Adj x13 x14 → x13 ∈ x12 ∨ x14 ∈ x12) → x2 ≤ x12.card) →
        PEqualNP.MetaComplexity.Monotone2 x6 →
        x1 ≤ x6.output ∧ x6.output < x1 + x6.size →
        (∀ (x14 : Fin x1 → Bool), PEqualNP.MetaComplexity.circuitFun x1 x6 x14 = Bool.true ↔ ∃ (x15 : Fin x1) (x16 : Fin x1), x4.Adj x15 x16 ∧ x14 x15 = Bool.true ∧ x14 x16 = Bool.true) →
        (∀ (x15 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 (PEqualNP.MetaComplexity.circuitFun x1 x6) x15 → x6.size ≤ x15) →
        (∀ (x16 : Fin x1), x7 x16 = List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x16) x6.gates) →
        (∀ (x17 : Fin x1), (∃ (x18 : Fin x1), x4.Adj x17 x18) → (2 : ℕ) ≤ (x7 x17).length) →
        (∀ (x18 : Fin x1), (x4.neighborSet x18).ncard = (3 : ℕ) → (x7 x18).length = (2 : ℕ) → ∀ x21 ∈ x7 x18, x21.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
        ((x4.neighborSet v0).ncard = (3 : ℕ) ∧ x7 v0 = [g1, g2] ∧ g1.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g2.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
        x4.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ))
    (hHasNot :
      ∀ (x1 x2 : ℕ) (x3 x4 : SimpleGraph (Fin x1)) (x5 : Fin x1) (x6 : PEqualNP.CircuitLowerBounds.Circuit) (x7 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate) (v0 : Fin x1) (g1 g2 : PEqualNP.CircuitLowerBounds.Gate),
        (∀ (x8 : Fin x1), (x3.neighborSet x8).ncard = (0 : ℕ) ∨ (x3.neighborSet x8).ncard = (3 : ℕ)) →
        (x3.neighborSet x5).ncard = (3 : ℕ) →
        (∀ (x10 : Fin x1) (x11 : x3.Walk x10 x10), x11.IsCycle → (7 : ℕ) ≤ x11.length) →
        x4 = x3.deleteIncidenceSet x5 →
        (∀ (x12 : Finset (Fin x1)), (∀ (x13 x14 : Fin x1), x4.Adj x13 x14 → x13 ∈ x12 ∨ x14 ∈ x12) → x2 ≤ x12.card) →
        PEqualNP.MetaComplexity.FanInTwo x6 →
        (∃ g ∈ x6.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
        x1 ≤ x6.output ∧ x6.output < x1 + x6.size →
        (∀ (x14 : Fin x1 → Bool), PEqualNP.MetaComplexity.circuitFun x1 x6 x14 = Bool.true ↔ ∃ (x15 : Fin x1) (x16 : Fin x1), x4.Adj x15 x16 ∧ x14 x15 = Bool.true ∧ x14 x16 = Bool.true) →
        (∀ (x15 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 (PEqualNP.MetaComplexity.circuitFun x1 x6) x15 → x6.size ≤ x15) →
        (∀ (x16 : Fin x1), x7 x16 = List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x16) x6.gates) →
        (∀ (x17 : Fin x1), (∃ (x18 : Fin x1), x4.Adj x17 x18) → (2 : ℕ) ≤ (x7 x17).length) →
        (∀ (x18 : Fin x1), (x4.neighborSet x18).ncard = (3 : ℕ) → (x7 x18).length = (2 : ℕ) → ∀ x21 ∈ x7 x18, x21.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
        ((x4.neighborSet v0).ncard = (3 : ℕ) ∧ x7 v0 = [g1, g2] ∧ g1.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g2.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
        x4.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ)) :
    ∀ (x1 x2 : ℕ) (x3 x4 : SimpleGraph (Fin x1)) (x5 : Fin x1) (x6 : PEqualNP.CircuitLowerBounds.Circuit) (x7 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate), (∀ (x8 : Fin x1), (x3.neighborSet x8).ncard = (0 : ℕ) ∨ (x3.neighborSet x8).ncard = (3 : ℕ)) → (x3.neighborSet x5).ncard = (3 : ℕ) → (∀ (x10 : Fin x1) (x11 : x3.Walk x10 x10), x11.IsCycle → (7 : ℕ) ≤ x11.length) → x4 = x3.deleteIncidenceSet x5 → (∀ (x12 : Finset (Fin x1)), (∀ (x13 x14 : Fin x1), x4.Adj x13 x14 → x13 ∈ x12 ∨ x14 ∈ x12) → x2 ≤ x12.card) → PEqualNP.MetaComplexity.FanInTwo x6 → (∀ (x14 : Fin x1 → Bool), PEqualNP.MetaComplexity.circuitFun x1 x6 x14 = Bool.true ↔ ∃ (x15 : Fin x1) (x16 : Fin x1), x4.Adj x15 x16 ∧ x14 x15 = Bool.true ∧ x14 x16 = Bool.true) → (∀ (x15 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 (PEqualNP.MetaComplexity.circuitFun x1 x6) x15 → x6.size ≤ x15) → (∀ (x16 : Fin x1), x7 x16 = List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x16) x6.gates) → (∀ (x17 : Fin x1), (∃ (x18 : Fin x1), x4.Adj x17 x18) → (2 : ℕ) ≤ (x7 x17).length) → (∀ (x18 : Fin x1), (x4.neighborSet x18).ncard = (3 : ℕ) → (x7 x18).length = (2 : ℕ) → ∀ x21 ∈ x7 x18, x21.op = PEqualNP.CircuitLowerBounds.GateOp.or) → (∃ (x19 : Fin x1), (x4.neighborSet x19).ncard = (3 : ℕ) ∧ (x7 x19).length = (2 : ℕ)) → x4.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ) := by
  intro n k G H vDel C reads hDeg3 hDelDeg hGirth hH hVC hFan hSpec hMin hReads hGe2 hAllOr hEx
  obtain ⟨v0, hv0Deg, hv0Len⟩ := hEx
  have hNe0 : (H.neighborSet v0).ncard ≠ 0 := by omega
  obtain ⟨u0, hu0⟩ := Set.nonempty_of_ncard_ne_zero hNe0
  have huv : H.Adj v0 u0 := hu0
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
  let xuv : Fin n → Bool := fun i => decide (i = v0 ∨ i = u0)
  have hCuv : C.eval (List.ofFn xuv) = true :=
    (hSpec xuv).mpr ⟨v0, u0, huv, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩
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
    let xS : Fin n → Bool := fun i => decide (i = w0)
    have hCS : C.eval (List.ofFn xS) = false := by
      cases h : C.eval (List.ofFn xS)
      · rfl
      · rcases (hSpec xS).mp h with ⟨p, q, hpq, hxp, hxq⟩
        have hpw : p = w0 := of_decide_eq_true hxp
        have hqw : q = w0 := of_decide_eq_true hxq
        rw [hpw, hqw] at hpq
        exact False.elim (H.ne_of_adj hpq rfl)
    have hev : (C.gates.foldl step (List.ofFn xS)).getD C.output false = false := hCS
    rw [hPref C.gates (List.ofFn xS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  have hAllOrV0 := hAllOr v0 hv0Deg hv0Len
  cases hL : reads v0 with
  | nil =>
    rw [hL] at hv0Len
    exact Nat.noConfusion hv0Len
  | cons g1 tl1 =>
    cases tl1 with
    | nil =>
      rw [hL] at hv0Len
      exact Nat.noConfusion (Nat.succ.inj hv0Len)
    | cons g2 tl2 =>
      cases tl2 with
      | cons g3 tl3 =>
        rw [hL] at hv0Len
        exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hv0Len))
      | nil =>
        have hg1Or : g1.op = PEqualNP.CircuitLowerBounds.GateOp.or :=
          hAllOrV0 g1 (by rw [hL]; exact List.mem_cons_self)
        have hg2Or : g2.op = PEqualNP.CircuitLowerBounds.GateOp.or :=
          hAllOrV0 g2 (by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        by_cases hNot : ∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
        · exact hHasNot n k G H vDel C reads v0 g1 g2 hDeg3 hDelDeg hGirth hH hVC hFan hNot ⟨hOutGe, hOutLt⟩ hSpec hMin hReads hGe2 hAllOr ⟨hv0Deg, hL, hg1Or, hg2Or⟩
        · have hMono2 : PEqualNP.MetaComplexity.Monotone2 C := by
            intro g hg
            have hf := hFan g hg
            refine ⟨?_, hf.2⟩
            rcases hf.1 with hAnd | hOr | hNg
            · exact Or.inl hAnd
            · exact Or.inr hOr
            · exact False.elim (hNot ⟨g, hg, hNg⟩)
          exact hMono n k G H vDel C reads v0 g1 g2 hDeg3 hDelDeg hGirth hH hVC hMono2 ⟨hOutGe, hOutLt⟩ hSpec hMin hReads hGe2 hAllOr ⟨hv0Deg, hL, hg1Or, hg2Or⟩
