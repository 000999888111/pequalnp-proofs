import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18898_3
    (hOutAnd :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 x5 x6 : Finset (Fin x1)),
        Disjoint x5 x6 →
        x5 ∪ x6 = Finset.univ \ x4 →
        x5.card = x6.card →
        (3 : ℕ) ≤ x5.card →
        (∀ (x11 x12 : Fin x1), x2.Adj x11 x12 → x11 ∈ x5 ∧ x12 ∈ x6 ∨ x11 ∈ x6 ∧ x12 ∈ x5) →
        (∀ x12 ∉ x4, (x2.neighborSet x12).ncard = (3 : ℕ)) →
        (∀ (x13 : Fin x1) (x14 : x2.Walk x13 x13), x14.IsCycle → (8 : ℕ) ≤ x14.length) →
        ∀ (x14 : PEqualNP.CircuitLowerBounds.Circuit),
          PEqualNP.MetaComplexity.IsMinimalCircuit x1 x14 →
          PEqualNP.EdgeOwnership.AndOrOnly x14 →
          x1 ≤ x14.output ∧ PEqualNP.ReadTwo.isAnd x14 (x14.output - x1) →
          PEqualNP.MetaComplexity.circuitFun x1 x14 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ →
          x14.size + (1 : ℕ) < (4 : ℕ) * x5.card →
          ∃ (x19 : Fin x1) (x20 : Fin x1), x19 ∉ x4 ∧ x20 ∉ x4 ∧ x19 ≠ x20 ∧ ¬x2.Adj x19 x20 ∧ ∃ (x21 : ℕ), x21 + (8 : ℕ) ≤ x14.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x22 : Fin x1 → Bool) => PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ (Function.update (Function.update x22 x19 Bool.false) x20 Bool.false)) x21)
    (hOutOr :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 x5 x6 : Finset (Fin x1)),
        Disjoint x5 x6 →
        x5 ∪ x6 = Finset.univ \ x4 →
        x5.card = x6.card →
        (3 : ℕ) ≤ x5.card →
        (∀ (x11 x12 : Fin x1), x2.Adj x11 x12 → x11 ∈ x5 ∧ x12 ∈ x6 ∨ x11 ∈ x6 ∧ x12 ∈ x5) →
        (∀ x12 ∉ x4, (x2.neighborSet x12).ncard = (3 : ℕ)) →
        (∀ (x13 : Fin x1) (x14 : x2.Walk x13 x13), x14.IsCycle → (8 : ℕ) ≤ x14.length) →
        ∀ (x14 : PEqualNP.CircuitLowerBounds.Circuit),
          PEqualNP.MetaComplexity.IsMinimalCircuit x1 x14 →
          PEqualNP.EdgeOwnership.AndOrOnly x14 →
          x1 ≤ x14.output ∧ PEqualNP.ReadTwo.isOr x14 (x14.output - x1) →
          PEqualNP.MetaComplexity.circuitFun x1 x14 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ →
          x14.size + (1 : ℕ) < (4 : ℕ) * x5.card →
          ∃ (x19 : Fin x1) (x20 : Fin x1), x19 ∉ x4 ∧ x20 ∉ x4 ∧ x19 ≠ x20 ∧ ¬x2.Adj x19 x20 ∧ ∃ (x21 : ℕ), x21 + (8 : ℕ) ≤ x14.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x22 : Fin x1 → Bool) => PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ (Function.update (Function.update x22 x19 Bool.false) x20 Bool.false)) x21) :
    ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 x5 x6 : Finset (Fin x1)), Disjoint x5 x6 → x5 ∪ x6 = Finset.univ \ x4 → x5.card = x6.card → (3 : ℕ) ≤ x5.card → (∀ (x11 x12 : Fin x1), x2.Adj x11 x12 → x11 ∈ x5 ∧ x12 ∈ x6 ∨ x11 ∈ x6 ∧ x12 ∈ x5) → (∀ x12 ∉ x4, (x2.neighborSet x12).ncard = (3 : ℕ)) → (∀ (x13 : Fin x1) (x14 : x2.Walk x13 x13), x14.IsCycle → (8 : ℕ) ≤ x14.length) → ∀ (x14 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.IsMinimalCircuit x1 x14 → PEqualNP.EdgeOwnership.AndOrOnly x14 → PEqualNP.MetaComplexity.circuitFun x1 x14 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ → x14.size + (1 : ℕ) < (4 : ℕ) * x5.card → ∃ (x19 : Fin x1) (x20 : Fin x1), x19 ∉ x4 ∧ x20 ∉ x4 ∧ x19 ≠ x20 ∧ ¬x2.Adj x19 x20 ∧ ∃ (x21 : ℕ), x21 + (8 : ℕ) ≤ x14.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x22 : Fin x1 → Bool) => PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ (Function.update (Function.update x22 x19 Bool.false) x20 Bool.false)) x21 := by
  intro n G _ A B1 B2 hDisj hUni hEqCard hGe3 hBip hDeg hGirth C hMin hAO hFun hSz
  obtain ⟨u, huB1⟩ := Finset.card_pos.mp (by omega : 0 < B1.card)
  have huNotA : u ∉ A := by
    have huU : u ∈ B1 ∪ B2 := Finset.mem_union_left B2 huB1
    rw [hUni] at huU
    exact (Finset.mem_sdiff.mp huU).2
  have hDegU : (G.neighborSet u).ncard = (3 : ℕ) := hDeg u huNotA
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet u).ncard ≠ 0)
  have huv : G.Adj u v := hv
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
  have hCuv : C.eval (List.ofFn xuv) = true := by
    have h1 := congrFun hFun xuv
    change C.eval (List.ofFn xuv) = (decide (∃ a ∈ (∅ : Finset (Fin n)), xuv a = true) || decide (∃ p q, G.Adj p q ∧ xuv p = true ∧ xuv q = true)) at h1
    rw [h1, Bool.or_eq_true]
    exact Or.inr (decide_eq_true ⟨u, v, huv, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩)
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
      have h1 := congrFun hFun xS
      change C.eval (List.ofFn xS) = (decide (∃ a ∈ (∅ : Finset (Fin n)), xS a = true) || decide (∃ p q, G.Adj p q ∧ xS p = true ∧ xS q = true)) at h1
      rw [h1, Bool.or_eq_false_iff]
      constructor
      · exact decide_eq_false (fun h => by rcases h with ⟨a, ha, _⟩; exact Finset.notMem_empty a ha)
      · exact decide_eq_false (fun h => by
          rcases h with ⟨p, q, hpq, hxp, hxq⟩
          have hpw : p = w0 := of_decide_eq_true hxp
          have hqw : q = w0 := of_decide_eq_true hxq
          rw [hpw, hqw] at hpq
          exact G.ne_of_adj hpq rfl)
    have hev : (C.gates.foldl step (List.ofFn xS)).getD C.output false = false := hCS
    rw [hPref C.gates (List.ofFn xS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  have hkLt : C.output - n < C.gates.length := by
    change C.output < n + C.gates.length at hOutLt
    omega
  have hgaOut : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - n) = C.gates[C.output - n]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases hAO (C.gates[C.output - n]'hkLt) (List.getElem_mem hkLt) with hAnd | hOr
  · exact hOutAnd n G A B1 B2 hDisj hUni hEqCard hGe3 hBip hDeg hGirth C hMin hAO ⟨hOutGe, hkLt, by rw [hgaOut]; exact hAnd⟩ hFun hSz
  · exact hOutOr n G A B1 B2 hDisj hUni hEqCard hGe3 hBip hDeg hGirth C hMin hAO ⟨hOutGe, hkLt, by rw [hgaOut]; exact hOr⟩ hFun hSz
