import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8259_3
    (hUniqueNot :
      ∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) (x4 : Finset (Fin x1)) (x5 : (Fin x1 → Bool) → Bool) (x6 : PEqualNP.CircuitLowerBounds.Circuit) (v0 : Fin x1) (g0 : PEqualNP.CircuitLowerBounds.Gate),
        (∀ x7 ∉ x4, (x3.neighborSet x7).ncard = (3 : ℕ)) →
        (∀ (x8 : Fin x1) (x9 : x3.Walk x8 x8), x9.IsCycle → (7 : ℕ) ≤ x9.length) →
        (∀ (x9 x10 : Fin x1), x3.Adj x9 x10 → x9 ∉ x4) →
        (∃ (x10 : Fin x1) (x11 : Fin x1), x3.Adj x10 x11) →
        (∀ (x11 : Finset (Fin x1)), (∀ (x12 x13 : Fin x1), x3.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) → x2 ≤ x11.card) →
        (∀ (x12 : Fin x1 → Bool), x5 x12 = Bool.true ↔ (∃ x13 ∈ x4, x12 x13 = Bool.true) ∨ ∃ (x13 : Fin x1) (x14 : Fin x1), x3.Adj x13 x14 ∧ x12 x13 = Bool.true ∧ x12 x14 = Bool.true) →
        PEqualNP.MetaComplexity.FanInTwo x6 →
        x1 ≤ x6.output ∧ x6.output < x1 + x6.size →
        PEqualNP.MetaComplexity.circuitFun x1 x6 = x5 →
        (∀ (x15 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 x5 x15 → x6.size ≤ x15) →
        v0 ∉ x4 ∧
          List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑v0) x6.gates = [g0] ∧
          g0.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧
          (∀ x17 ∈ x6.gates, ∀ (x19 : Fin x1), x19 ≠ v0 → x17.inputs = [↑v0, ↑x19] ∨ x17.inputs = [↑x19, ↑v0] → x17.op ≠ PEqualNP.CircuitLowerBounds.GateOp.and ∧ (x17.op = PEqualNP.CircuitLowerBounds.GateOp.or → x19 ∈ x4)) →
        x4.card + x3.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ))
    (hUniqueMono :
      ∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) (x4 : Finset (Fin x1)) (x5 : (Fin x1 → Bool) → Bool) (x6 : PEqualNP.CircuitLowerBounds.Circuit) (v0 : Fin x1) (g0 : PEqualNP.CircuitLowerBounds.Gate),
        (∀ x7 ∉ x4, (x3.neighborSet x7).ncard = (3 : ℕ)) →
        (∀ (x8 : Fin x1) (x9 : x3.Walk x8 x8), x9.IsCycle → (7 : ℕ) ≤ x9.length) →
        (∀ (x9 x10 : Fin x1), x3.Adj x9 x10 → x9 ∉ x4) →
        (∃ (x10 : Fin x1) (x11 : Fin x1), x3.Adj x10 x11) →
        (∀ (x11 : Finset (Fin x1)), (∀ (x12 x13 : Fin x1), x3.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) → x2 ≤ x11.card) →
        (∀ (x12 : Fin x1 → Bool), x5 x12 = Bool.true ↔ (∃ x13 ∈ x4, x12 x13 = Bool.true) ∨ ∃ (x13 : Fin x1) (x14 : Fin x1), x3.Adj x13 x14 ∧ x12 x13 = Bool.true ∧ x12 x14 = Bool.true) →
        PEqualNP.MetaComplexity.FanInTwo x6 →
        x1 ≤ x6.output ∧ x6.output < x1 + x6.size →
        PEqualNP.MetaComplexity.circuitFun x1 x6 = x5 →
        (∀ (x15 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 x5 x15 → x6.size ≤ x15) →
        v0 ∉ x4 ∧
          List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑v0) x6.gates = [g0] ∧
          (g0.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g0.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
          (∀ x17 ∈ x6.gates, ∀ (x19 : Fin x1), x19 ≠ v0 → x17.inputs = [↑v0, ↑x19] ∨ x17.inputs = [↑x19, ↑v0] → x17.op ≠ PEqualNP.CircuitLowerBounds.GateOp.and ∧ (x17.op = PEqualNP.CircuitLowerBounds.GateOp.or → x19 ∈ x4)) →
        x4.card + x3.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ)) :
    ∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) (x4 : Finset (Fin x1)) (x5 : (Fin x1 → Bool) → Bool) (x6 : PEqualNP.CircuitLowerBounds.Circuit), (∀ x7 ∉ x4, (x3.neighborSet x7).ncard = (3 : ℕ)) → (∀ (x8 : Fin x1) (x9 : x3.Walk x8 x8), x9.IsCycle → (7 : ℕ) ≤ x9.length) → (∀ (x9 x10 : Fin x1), x3.Adj x9 x10 → x9 ∉ x4) → (∃ (x10 : Fin x1) (x11 : Fin x1), x3.Adj x10 x11) → (∀ (x11 : Finset (Fin x1)), (∀ (x12 x13 : Fin x1), x3.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) → x2 ≤ x11.card) → (∀ (x12 : Fin x1 → Bool), x5 x12 = Bool.true ↔ (∃ x13 ∈ x4, x12 x13 = Bool.true) ∨ ∃ (x13 : Fin x1) (x14 : Fin x1), x3.Adj x13 x14 ∧ x12 x13 = Bool.true ∧ x12 x14 = Bool.true) → PEqualNP.MetaComplexity.FanInTwo x6 → PEqualNP.MetaComplexity.circuitFun x1 x6 = x5 → (∀ (x15 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 x5 x15 → x6.size ≤ x15) → (∃ x16 ∉ x4, (List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x16) x6.gates).length = (1 : ℕ) ∧ ∀ x17 ∈ x6.gates, ∀ (x19 : Fin x1), x19 ≠ x16 → x17.inputs = [↑x16, ↑x19] ∨ x17.inputs = [↑x19, ↑x16] → x17.op ≠ PEqualNP.CircuitLowerBounds.GateOp.and ∧ (x17.op = PEqualNP.CircuitLowerBounds.GateOp.or → x19 ∈ x4)) → x4.card + x3.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ) := by
  intro n k G A f C hDeg hGirth hNoA hEdge hVC hSpec hFan hFun hMin hEx
  obtain ⟨u, v, huv⟩ := hEdge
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
  have hfuv : f xuv = true :=
    (hSpec xuv).mpr (Or.inr ⟨u, v, huv, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩)
  have hCuv : C.eval (List.ofFn xuv) = true := (congrFun hFun xuv).trans hfuv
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
      have hfS : f xS = false := by
        cases h : f xS
        · rfl
        · rcases (hSpec xS).mp h with ⟨a, haA, hxa⟩ | ⟨p, q, hpq, hxp, hxq⟩
          · have haw : a = w0 := of_decide_eq_true hxa
            exact False.elim (hwA (haw ▸ haA))
          · have hpw : p = w0 := of_decide_eq_true hxp
            have hqw : q = w0 := of_decide_eq_true hxq
            rw [hpw, hqw] at hpq
            exact False.elim (G.ne_of_adj hpq rfl)
      have hCS : C.eval (List.ofFn xS) = false := (congrFun hFun xS).trans hfS
      have hev : (C.gates.foldl step (List.ofFn xS)).getD C.output false = false := hCS
      rw [hPref C.gates (List.ofFn xS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = w0) = false at hev
      rw [decide_eq_true rfl] at hev
      exact Bool.noConfusion hev
  obtain ⟨v0, hv0NotA, hLen1, hRest⟩ := hEx
  cases hL : List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑v0) C.gates with
  | nil =>
    rw [hL] at hLen1
    exact Nat.noConfusion hLen1
  | cons g0 tl =>
    cases tl with
    | cons g1 tl2 =>
      rw [hL] at hLen1
      exact Nat.noConfusion (Nat.succ.inj hLen1)
    | nil =>
      have hg0Mem : g0 ∈ List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑v0) C.gates := by
        rw [hL]
        exact List.mem_cons_self
      have hg0Gates : g0 ∈ C.gates := (List.mem_filter.mp hg0Mem).1
      rcases (hFan g0 hg0Gates).1 with hAnd | hOr | hNot
      · exact hUniqueMono n k G A f C v0 g0 hDeg hGirth hNoA ⟨u, v, huv⟩ hVC hSpec hFan ⟨hOutGe, hOutLt⟩ hFun hMin ⟨hv0NotA, hL, Or.inl hAnd, hRest⟩
      · exact hUniqueMono n k G A f C v0 g0 hDeg hGirth hNoA ⟨u, v, huv⟩ hVC hSpec hFan ⟨hOutGe, hOutLt⟩ hFun hMin ⟨hv0NotA, hL, Or.inr hOr, hRest⟩
      · exact hUniqueNot n k G A f C v0 g0 hDeg hGirth hNoA ⟨u, v, huv⟩ hVC hSpec hFan ⟨hOutGe, hOutLt⟩ hFun hMin ⟨hv0NotA, hL, hNot, hRest⟩
