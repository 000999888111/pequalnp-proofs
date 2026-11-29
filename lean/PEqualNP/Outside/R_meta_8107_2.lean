import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8107_2
    (hNot :
      ∀ (x1 x2 : ℕ) (x3 x4 : SimpleGraph (Fin x1)) (x5 : Fin x1) (x6 : PEqualNP.CircuitLowerBounds.Circuit) (x7 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate) (v0 u0 : Fin x1) (g0 : PEqualNP.CircuitLowerBounds.Gate),
        (∀ (x8 : Fin x1), (x3.neighborSet x8).ncard = (0 : ℕ) ∨ (x3.neighborSet x8).ncard = (3 : ℕ)) →
        (x3.neighborSet x5).ncard = (3 : ℕ) →
        (∀ (x10 : Fin x1) (x11 : x3.Walk x10 x10), x11.IsCycle → (7 : ℕ) ≤ x11.length) →
        x4 = x3.deleteIncidenceSet x5 →
        (∀ (x12 : Finset (Fin x1)), (∀ (x13 x14 : Fin x1), x4.Adj x13 x14 → x13 ∈ x12 ∨ x14 ∈ x12) → x2 ≤ x12.card) →
        PEqualNP.MetaComplexity.FanInTwo x6 →
        (∀ (x14 : Fin x1 → Bool), PEqualNP.MetaComplexity.circuitFun x1 x6 x14 = Bool.true ↔ ∃ (x15 : Fin x1) (x16 : Fin x1), x4.Adj x15 x16 ∧ x14 x15 = Bool.true ∧ x14 x16 = Bool.true) →
        (∀ (x15 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 (PEqualNP.MetaComplexity.circuitFun x1 x6) x15 → x6.size ≤ x15) →
        (∀ (x16 : Fin x1), x7 x16 = List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x16) x6.gates) →
        x4.Adj v0 u0 →
        x7 v0 = [g0] →
        g0.op = PEqualNP.CircuitLowerBounds.GateOp.not →
        x1 ≤ x6.output ∧ x6.output < x1 + x6.size →
        x4.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ))
    (hAndOr :
      ∀ (x1 x2 : ℕ) (x3 x4 : SimpleGraph (Fin x1)) (x5 : Fin x1) (x6 : PEqualNP.CircuitLowerBounds.Circuit) (x7 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate) (v0 u0 : Fin x1) (g0 : PEqualNP.CircuitLowerBounds.Gate),
        (∀ (x8 : Fin x1), (x3.neighborSet x8).ncard = (0 : ℕ) ∨ (x3.neighborSet x8).ncard = (3 : ℕ)) →
        (x3.neighborSet x5).ncard = (3 : ℕ) →
        (∀ (x10 : Fin x1) (x11 : x3.Walk x10 x10), x11.IsCycle → (7 : ℕ) ≤ x11.length) →
        x4 = x3.deleteIncidenceSet x5 →
        (∀ (x12 : Finset (Fin x1)), (∀ (x13 x14 : Fin x1), x4.Adj x13 x14 → x13 ∈ x12 ∨ x14 ∈ x12) → x2 ≤ x12.card) →
        PEqualNP.MetaComplexity.FanInTwo x6 →
        (∀ (x14 : Fin x1 → Bool), PEqualNP.MetaComplexity.circuitFun x1 x6 x14 = Bool.true ↔ ∃ (x15 : Fin x1) (x16 : Fin x1), x4.Adj x15 x16 ∧ x14 x15 = Bool.true ∧ x14 x16 = Bool.true) →
        (∀ (x15 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 (PEqualNP.MetaComplexity.circuitFun x1 x6) x15 → x6.size ≤ x15) →
        (∀ (x16 : Fin x1), x7 x16 = List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x16) x6.gates) →
        x4.Adj v0 u0 →
        x7 v0 = [g0] →
        (g0.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g0.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
        x1 ≤ x6.output ∧ x6.output < x1 + x6.size →
        x4.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ)) :
    ∀ (x1 x2 : ℕ) (x3 x4 : SimpleGraph (Fin x1)) (x5 : Fin x1) (x6 : PEqualNP.CircuitLowerBounds.Circuit) (x7 : Fin x1 → List PEqualNP.CircuitLowerBounds.Gate), (∀ (x8 : Fin x1), (x3.neighborSet x8).ncard = (0 : ℕ) ∨ (x3.neighborSet x8).ncard = (3 : ℕ)) → (x3.neighborSet x5).ncard = (3 : ℕ) → (∀ (x10 : Fin x1) (x11 : x3.Walk x10 x10), x11.IsCycle → (7 : ℕ) ≤ x11.length) → x4 = x3.deleteIncidenceSet x5 → (∀ (x12 : Finset (Fin x1)), (∀ (x13 x14 : Fin x1), x4.Adj x13 x14 → x13 ∈ x12 ∨ x14 ∈ x12) → x2 ≤ x12.card) → PEqualNP.MetaComplexity.FanInTwo x6 → (∀ (x14 : Fin x1 → Bool), PEqualNP.MetaComplexity.circuitFun x1 x6 x14 = Bool.true ↔ ∃ (x15 : Fin x1) (x16 : Fin x1), x4.Adj x15 x16 ∧ x14 x15 = Bool.true ∧ x14 x16 = Bool.true) → (∀ (x15 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 (PEqualNP.MetaComplexity.circuitFun x1 x6) x15 → x6.size ≤ x15) → (∀ (x16 : Fin x1), x7 x16 = List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x16) x6.gates) → (∃ (x17 : Fin x1), (∃ (x18 : Fin x1), x4.Adj x17 x18) ∧ (x7 x17).length = (1 : ℕ)) → x4.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ) := by
  intro x1 x2 x3 x4 x5 x6 x7 hdeg hdeg5 hgirth hdel hvc hfan hspec hmin hflt hex
  rcases hex with ⟨v0, ⟨u0, hadj⟩, hlen1⟩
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
  have hTrue : PEqualNP.MetaComplexity.circuitFun x1 x6 (fun _ => true) = true :=
    (hspec (fun _ => true)).mpr ⟨v0, u0, hadj, rfl, rfl⟩
  have hOutLt : x6.output < x1 + x6.size := by
    by_contra hge
    have hge : x1 + x6.size ≤ x6.output := Nat.le_of_not_lt hge
    have hev : (x6.gates.foldl step (List.ofFn (fun (_ : Fin x1) => true))).getD x6.output false = true := hTrue
    have hl : (x6.gates.foldl step (List.ofFn (fun (_ : Fin x1) => true))).length = x1 + x6.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (x6.gates.foldl step (List.ofFn (fun (_ : Fin x1) => true))).getD x6.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : x1 ≤ x6.output := by
    by_contra hlt
    have hlt : x6.output < x1 := Nat.lt_of_not_ge hlt
    let w0 : Fin x1 := ⟨x6.output, hlt⟩
    let fS : Fin x1 → Bool := fun i => decide (i = w0)
    have hCfS : PEqualNP.MetaComplexity.circuitFun x1 x6 fS = false := by
      cases h : PEqualNP.MetaComplexity.circuitFun x1 x6 fS
      · rfl
      · rcases (hspec fS).mp h with ⟨p, q, hpq, hp, hq⟩
        have hpw : p = w0 := of_decide_eq_true hp
        have hqw : q = w0 := of_decide_eq_true hq
        rw [hpw, hqw] at hpq
        exact False.elim (x4.loopless.irrefl w0 hpq)
    have hev : (x6.gates.foldl step (List.ofFn fS)).getD x6.output false = false := hCfS
    rw [hPref x6.gates (List.ofFn fS) x6.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  rcases hlist : x7 v0 with _ | ⟨g0, r⟩
  · rw [hlist] at hlen1
    exact False.elim (Nat.zero_ne_one hlen1)
  · rcases r with _ | ⟨g1, r'⟩
    · have hg0mem : g0 ∈ x6.gates := by
        have hm : g0 ∈ x7 v0 := by rw [hlist]; exact List.mem_cons_self
        rw [hflt v0] at hm
        exact (List.mem_filter.mp hm).1
      rcases (hfan g0 hg0mem).1 with hAnd | hOr | hNotOp
      · exact hAndOr x1 x2 x3 x4 x5 x6 x7 v0 u0 g0 hdeg hdeg5 hgirth hdel hvc hfan hspec hmin hflt hadj hlist (Or.inl hAnd) ⟨hOutGe, hOutLt⟩
      · exact hAndOr x1 x2 x3 x4 x5 x6 x7 v0 u0 g0 hdeg hdeg5 hgirth hdel hvc hfan hspec hmin hflt hadj hlist (Or.inr hOr) ⟨hOutGe, hOutLt⟩
      · exact hNot x1 x2 x3 x4 x5 x6 x7 v0 u0 g0 hdeg hdeg5 hgirth hdel hvc hfan hspec hmin hflt hadj hlist hNotOp ⟨hOutGe, hOutLt⟩
    · rw [hlist] at hlen1
      simp only [List.length_cons] at hlen1
      omega
