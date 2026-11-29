import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_7905_2
    (hOutOr :
      ∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) [x4 : DecidableRel x3.Adj] (x5 : Finset (Fin x1)) (x6 : PEqualNP.CircuitLowerBounds.Circuit),
        (∀ x7 ∉ x5, (x3.neighborSet x7).ncard = (3 : ℕ)) →
        (∀ (x8 : Fin x1) (x9 : x3.Walk x8 x8), x9.IsCycle → (7 : ℕ) ≤ x9.length) →
        (∀ (x9 x10 : Fin x1), x3.Adj x9 x10 → x9 ∉ x5) →
        (∃ (x10 : Fin x1) (x11 : Fin x1), x3.Adj x10 x11) →
        (∀ (x11 : Finset (Fin x1)), (∀ (x12 x13 : Fin x1), x3.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) → x2 ≤ x11.card) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x6 →
        x1 ≤ x6.output ∧ x6.output < x1 + x6.size →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x6 (x6.output - x1)).op = PEqualNP.CircuitLowerBounds.GateOp.or →
        (2 : ℕ) ≤ x6.size →
        PEqualNP.MetaComplexity.circuitFun x1 x6 = PEqualNP.MetaComplexity.NestedCover.graphFun x3 x5 →
        ∀ x14 ∉ x5, ∀ (x16 : PEqualNP.CircuitLowerBounds.Gate) (k : ℕ),
          k < x6.size →
          x1 + k ≠ x6.output →
          PEqualNP.MetaComplexity.NestedCover.gateAt x6 k = x16 →
          List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x14) x6.gates = [x16] →
          x16.op = PEqualNP.CircuitLowerBounds.GateOp.not →
          x16.inputs.head? = Option.some ↑x14 →
          x5.card + x3.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ))
    (hOutAndNot :
      ∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) [x4 : DecidableRel x3.Adj] (x5 : Finset (Fin x1)) (x6 : PEqualNP.CircuitLowerBounds.Circuit),
        (∀ x7 ∉ x5, (x3.neighborSet x7).ncard = (3 : ℕ)) →
        (∀ (x8 : Fin x1) (x9 : x3.Walk x8 x8), x9.IsCycle → (7 : ℕ) ≤ x9.length) →
        (∀ (x9 x10 : Fin x1), x3.Adj x9 x10 → x9 ∉ x5) →
        (∃ (x10 : Fin x1) (x11 : Fin x1), x3.Adj x10 x11) →
        (∀ (x11 : Finset (Fin x1)), (∀ (x12 x13 : Fin x1), x3.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) → x2 ≤ x11.card) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x6 →
        x1 ≤ x6.output ∧ x6.output < x1 + x6.size →
        ((PEqualNP.MetaComplexity.NestedCover.gateAt x6 (x6.output - x1)).op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ (PEqualNP.MetaComplexity.NestedCover.gateAt x6 (x6.output - x1)).op = PEqualNP.CircuitLowerBounds.GateOp.not) →
        (2 : ℕ) ≤ x6.size →
        PEqualNP.MetaComplexity.circuitFun x1 x6 = PEqualNP.MetaComplexity.NestedCover.graphFun x3 x5 →
        ∀ x14 ∉ x5, ∀ (x16 : PEqualNP.CircuitLowerBounds.Gate) (k : ℕ),
          k < x6.size →
          x1 + k ≠ x6.output →
          PEqualNP.MetaComplexity.NestedCover.gateAt x6 k = x16 →
          List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x14) x6.gates = [x16] →
          x16.op = PEqualNP.CircuitLowerBounds.GateOp.not →
          x16.inputs.head? = Option.some ↑x14 →
          x5.card + x3.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ)) :
    ∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) [x4 : DecidableRel x3.Adj] (x5 : Finset (Fin x1)) (x6 : PEqualNP.CircuitLowerBounds.Circuit), (∀ x7 ∉ x5, (x3.neighborSet x7).ncard = (3 : ℕ)) → (∀ (x8 : Fin x1) (x9 : x3.Walk x8 x8), x9.IsCycle → (7 : ℕ) ≤ x9.length) → (∀ (x9 x10 : Fin x1), x3.Adj x9 x10 → x9 ∉ x5) → (∃ (x10 : Fin x1) (x11 : Fin x1), x3.Adj x10 x11) → (∀ (x11 : Finset (Fin x1)), (∀ (x12 x13 : Fin x1), x3.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) → x2 ≤ x11.card) → PEqualNP.MetaComplexity.IsMinimalCircuit x1 x6 → PEqualNP.MetaComplexity.circuitFun x1 x6 = PEqualNP.MetaComplexity.NestedCover.graphFun x3 x5 → ∀ x14 ∉ x5, ∀ (x16 : PEqualNP.CircuitLowerBounds.Gate), List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x14) x6.gates = [x16] → x16.op = PEqualNP.CircuitLowerBounds.GateOp.not → x16.inputs.head? = Option.some ↑x14 → x5.card + x3.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ) := by
  intro n tau G _ A C hDeg hGirth hNoA hExEdge hCovTau hMin hFun v0 hv0NotA g0 hFilt hg0Not hg0Head
  obtain ⟨u0, v1, huv⟩ := hExEdge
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
  have hPref : ∀ (gs hs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
      i < s.length + gs.length →
      ((gs ++ hs).foldl step s).getD i false = (gs.foldl step s).getD i false := by
    intro gs hs s i hi
    induction hs using List.reverseRecOn with
    | nil => simp
    | append_singleton hs h ih =>
      rw [← List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (((gs ++ hs).foldl step s) ++ [_]).getD i false = _
      have hl : ((gs ++ hs).foldl step s).length = s.length + (gs ++ hs).length := hLen (gs ++ hs) s
      rw [List.getD_append _ _ _ _ (by rw [hl, List.length_append]; omega)]
      exact ih
  have hPrefIn : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
      i < s.length → (gs.foldl step s).getD i false = s.getD i false := by
    intro gs s i hi
    have h := hPref [] gs s i (by simpa only [List.length_nil, Nat.add_zero] using hi)
    simpa only [List.nil_append, List.foldl_nil] using h
  let xuv : Fin n → Bool := fun i => decide (i = u0 ∨ i = v1)
  have hGuv : PEqualNP.MetaComplexity.NestedCover.graphFun G A xuv = true := by
    change (decide (∃ a ∈ A, xuv a = true) ||
      decide (∃ p q, G.Adj p q ∧ xuv p = true ∧ xuv q = true)) = true
    have hR : decide (∃ p q, G.Adj p q ∧ xuv p = true ∧ xuv q = true) = true :=
      decide_eq_true ⟨u0, v1, huv, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩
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
    · have huNotA : u0 ∉ A := hNoA u0 v1 huv
      have hvNotA : v1 ∉ A := hNoA v1 u0 huv.symm
      have hwNeU : w0 ≠ u0 := fun h => huNotA (h ▸ hwA)
      have hwNeV : w0 ≠ v1 := fun h => hvNotA (h ▸ hwA)
      have hev : (C.gates.foldl step (List.ofFn xuv)).getD C.output false = true := hCuv
      rw [hPrefIn C.gates (List.ofFn xuv) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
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
      have hCS : C.eval (List.ofFn xS) = false := by
        have h := congrFun hFun xS
        rw [hGS] at h
        exact h
      have hev : (C.gates.foldl step (List.ofFn xS)).getD C.output false = false := hCS
      rw [hPrefIn C.gates (List.ofFn xS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = w0) = false at hev
      rw [decide_eq_true rfl] at hev
      exact Bool.noConfusion hev
  have hg0Mem : g0 ∈ C.gates := by
    have hmemF : g0 ∈ List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑v0) C.gates := by
      rw [hFilt]
      exact List.mem_cons_self
    exact (List.mem_filter.mp hmemF).1
  obtain ⟨k, hkLt, hgkEq⟩ := List.mem_iff_getElem.mp hg0Mem
  have hkSz : k < C.size := hkLt
  have hgaK : PEqualNP.MetaComplexity.NestedCover.gateAt C k = g0 := by
    change C.gates.getD k ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩ = g0
    rw [List.getD_eq_getElem _ _ hkLt]
    exact hgkEq
  have hRunGate : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (j : ℕ) (hj : j < gs.length),
      (gs.foldl step s).getD (s.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun i => (gs.take j |>.foldl step s).getD i false) := by
    intro gs s j hj
    have hsplit : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
      have h1 := List.take_append_drop j gs
      have hdrop : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
      rw [hdrop] at h1
      simpa only [List.append_assoc, List.singleton_append] using h1.symm
    have hlenT : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
    have hlen1 : (gs.take j ++ [gs[j]]).length = j + 1 := by
      rw [List.length_append, hlenT, List.length_singleton]
    conv_lhs => rw [hsplit]
    rw [hPref (gs.take j ++ [gs[j]]) (gs.drop (j + 1)) s (s.length + j) (by rw [hlen1]; omega)]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (((gs.take j).foldl step s) ++ [gs[j].op.eval (gs[j].inputs.map fun i => ((gs.take j).foldl step s).getD i false)]).getD (s.length + j) false = _
    have hlenF : ((gs.take j).foldl step s).length = s.length + j := by
      rw [hLen, hlenT]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp only [hlenF, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hkNeOut : n + k ≠ C.output := by
    intro hEqOut
    let x0 : Fin n → Bool := fun _ => false
    have hG0 : PEqualNP.MetaComplexity.NestedCover.graphFun G A x0 = false := by
      change (decide (∃ a ∈ A, x0 a = true) ||
        decide (∃ p q, G.Adj p q ∧ x0 p = true ∧ x0 q = true)) = false
      have hL : decide (∃ a ∈ A, x0 a = true) = false :=
        decide_eq_false (by rintro ⟨_, _, h⟩; exact Bool.noConfusion h)
      have hR : decide (∃ p q, G.Adj p q ∧ x0 p = true ∧ x0 q = true) = false :=
        decide_eq_false (by rintro ⟨_, _, _, h, _⟩; exact Bool.noConfusion h)
      rw [hL, hR]
      rfl
    have hC0 : C.eval (List.ofFn x0) = false := by
      have h := congrFun hFun x0
      rw [hG0] at h
      exact h
    have hev : (C.gates.foldl step (List.ofFn x0)).getD (n + k) false = false := by
      rw [hEqOut]
      exact hC0
    have hrg := hRunGate C.gates (List.ofFn x0) k hkLt
    rw [List.length_ofFn] at hrg
    rw [hrg, hgkEq, hg0Not] at hev
    rcases hin : g0.inputs with _ | ⟨a, rest⟩
    · rw [hin] at hg0Head; cases hg0Head
    · rw [hin] at hg0Head
      have haEq : a = (v0 : ℕ) := Option.some.inj hg0Head
      rw [hin, haEq, List.map_cons] at hev
      change (!(((C.gates.take k).foldl step (List.ofFn x0)).getD (v0 : ℕ) false)) = false at hev
      rw [hPrefIn (C.gates.take k) (List.ofFn x0) (v0 : ℕ) (by rw [List.length_ofFn]; exact v0.isLt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [v0.isLt, ↓reduceDIte, Option.getD_some] at hev
      exact Bool.noConfusion hev
  have hSzGe2 : 2 ≤ C.size := by omega
  have houtLt : C.output - n < C.gates.length := by change C.output - n < C.size; omega
  have hgaOut : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - n) = C.gates[C.output - n]'houtLt :=
    List.getD_eq_getElem _ _ houtLt
  have hOp := (hMin.1 (C.gates[C.output - n]'houtLt) (List.getElem_mem houtLt)).1
  rcases hOp with hAnd | hOr | hNot
  · exact @hOutAndNot n tau G _ A C hDeg hGirth hNoA ⟨u0, v1, huv⟩ hCovTau hMin ⟨hOutGe, hOutLt⟩ (Or.inl (by rw [hgaOut]; exact hAnd)) hSzGe2 hFun v0 hv0NotA g0 k hkSz hkNeOut hgaK hFilt hg0Not hg0Head
  · exact @hOutOr n tau G _ A C hDeg hGirth hNoA ⟨u0, v1, huv⟩ hCovTau hMin ⟨hOutGe, hOutLt⟩ (by rw [hgaOut]; exact hOr) hSzGe2 hFun v0 hv0NotA g0 k hkSz hkNeOut hgaK hFilt hg0Not hg0Head
  · exact @hOutAndNot n tau G _ A C hDeg hGirth hNoA ⟨u0, v1, huv⟩ hCovTau hMin ⟨hOutGe, hOutLt⟩ (Or.inr (by rw [hgaOut]; exact hNot)) hSzGe2 hFun v0 hv0NotA g0 k hkSz hkNeOut hgaK hFilt hg0Not hg0Head
