import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18605_3
    (hOutAnd :
      ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit) (c : Finset (Fin (26 : ℕ))) (m : ℕ),
        (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
        PEqualNP.TopForm.IsLeastAO x1 x3 →
        PEqualNP.TopForm.TopForm x1 x3 →
        x3.size ≤ (64 : ℕ) →
        (26 : ℕ) ≤ x3.output ∧ PEqualNP.ReadTwo.isAnd x3 (x3.output - (26 : ℕ)) →
        have x8 : Finset ℕ := PEqualNP.TopForm.tops x1 x3;
        have x9 : Finset ℕ := PEqualNP.TopForm.junk x1 x3;
        have x10 : Finset (Sym2 (Fin (26 : ℕ))) := PEqualNP.TopForm.Ustar x1 x3;
        have x11 : Finset ℕ := PEqualNP.TopForm.orN x1 x3 \ PEqualNP.TopForm.lam x1 x3;
        x10.card ≤ (12 : ℕ) →
        PEqualNP.TopForm.centreless x1 x3 = ∅ →
        (2 : ℕ) ≤ x9.card →
        m ∈ PEqualNP.TopForm.mixing x1 x3 →
        (3 : ℕ) ≤ x10.card →
        (10 : ℕ) ≤ x8.card →
        x8.card + x9.card + x11.card ≤ (13 : ℕ) + x10.card →
        (52 : ℕ) ≤ (4 : ℕ) * x8.card + x10.card →
        PEqualNP.MetaComplexity.NestedCover.IsMinCover (x1.deleteEdges ↑x10) c →
        c.card ≤ x8.card →
        False)
    (hOutOr :
      ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit) (c : Finset (Fin (26 : ℕ))) (m : ℕ),
        (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
        PEqualNP.TopForm.IsLeastAO x1 x3 →
        PEqualNP.TopForm.TopForm x1 x3 →
        x3.size ≤ (64 : ℕ) →
        (26 : ℕ) ≤ x3.output ∧ PEqualNP.ReadTwo.isOr x3 (x3.output - (26 : ℕ)) →
        have x8 : Finset ℕ := PEqualNP.TopForm.tops x1 x3;
        have x9 : Finset ℕ := PEqualNP.TopForm.junk x1 x3;
        have x10 : Finset (Sym2 (Fin (26 : ℕ))) := PEqualNP.TopForm.Ustar x1 x3;
        have x11 : Finset ℕ := PEqualNP.TopForm.orN x1 x3 \ PEqualNP.TopForm.lam x1 x3;
        x10.card ≤ (12 : ℕ) →
        PEqualNP.TopForm.centreless x1 x3 = ∅ →
        (2 : ℕ) ≤ x9.card →
        m ∈ PEqualNP.TopForm.mixing x1 x3 →
        (3 : ℕ) ≤ x10.card →
        (10 : ℕ) ≤ x8.card →
        x8.card + x9.card + x11.card ≤ (13 : ℕ) + x10.card →
        (52 : ℕ) ≤ (4 : ℕ) * x8.card + x10.card →
        PEqualNP.MetaComplexity.NestedCover.IsMinCover (x1.deleteEdges ↑x10) c →
        c.card ≤ x8.card →
        False) :
    ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit),   (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →     PEqualNP.TopForm.IsLeastAO x1 x3 →       PEqualNP.TopForm.TopForm x1 x3 →         x3.size ≤ (64 : ℕ) →           have x8 : Finset ℕ := PEqualNP.TopForm.tops x1 x3;           have x9 : Finset ℕ := PEqualNP.TopForm.junk x1 x3;           have x10 : Finset (Sym2 (Fin (26 : ℕ))) := PEqualNP.TopForm.Ustar x1 x3;           have x11 : Finset ℕ := PEqualNP.TopForm.orN x1 x3 \ PEqualNP.TopForm.lam x1 x3;           x10.card ≤ (12 : ℕ) → PEqualNP.TopForm.centreless x1 x3 = ∅ → (2 : ℕ) ≤ x9.card → (1 : ℕ) ≤ (PEqualNP.TopForm.mixing x1 x3).card → (3 : ℕ) ≤ x10.card → x8.card + x9.card + x11.card ≤ (13 : ℕ) + x10.card → (52 : ℕ) ≤ (4 : ℕ) * x8.card + x10.card → (∀ (x19 : Finset (Fin (26 : ℕ))), PEqualNP.MetaComplexity.NestedCover.IsMinCover (x1.deleteEdges ↑x10) x19 → x19.card ≤ x8.card) → False := by
  intro x1 x2 x3 hEqG hL hTF hSz x8 x9 x10 x11 hULe hCent hJ hMix hUGe hSum hDeg hMinAll
  have hGe10 : (10 : ℕ) ≤ x8.card := by omega
  rcases Finset.card_pos.mp (by omega : (0 : ℕ) < (PEqualNP.TopForm.mixing x1 x3).card) with ⟨m, hm⟩
  have hExMin : ∃ (c : Finset (Fin (26 : ℕ))), PEqualNP.MetaComplexity.NestedCover.IsMinCover (x1.deleteEdges ↑x10) c := by
    classical
    let K : SimpleGraph (Fin (26 : ℕ)) := x1.deleteEdges ↑x10
    let covers : Finset (Finset (Fin (26 : ℕ))) :=
      Finset.univ.filter (fun T : Finset (Fin (26 : ℕ)) => K.IsVertexCover (T : Set (Fin (26 : ℕ))))
    have hUnivMem : (Finset.univ : Finset (Fin (26 : ℕ))) ∈ covers := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro u _ _
      exact Or.inl (Finset.mem_univ u)
    rcases Finset.exists_min_image covers Finset.card ⟨Finset.univ, hUnivMem⟩ with ⟨c, hcMem, hcMin⟩
    refine ⟨c, (Finset.mem_filter.mp hcMem).2, ?_⟩
    intro T' hT'
    exact hcMin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)
  rcases hExMin with ⟨c, hcMin⟩
  have hcLe : c.card ≤ x8.card := hMinAll c hcMin
  have hAdj013 : x1.Adj (0 : Fin (26 : ℕ)) (13 : Fin (26 : ℕ)) := by
    rw [hEqG, SimpleGraph.fromRel_adj]
    refine ⟨by decide, Or.inl ?_⟩
    decide
  have hFunEq : ∀ (f : Fin (26 : ℕ) → Bool), x3.eval (List.ofFn f) = PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ f :=
    fun f => congrFun hL.2.1 f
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
  have hTrue : x3.eval (List.ofFn (fun (_ : Fin (26 : ℕ)) => true)) = true := by
    rw [hFunEq (fun _ => true)]
    change (decide (∃ a ∈ (∅ : Finset (Fin (26 : ℕ))), true = true) ||
      decide (∃ u v : Fin (26 : ℕ), x1.Adj u v ∧ true = true ∧ true = true)) = true
    have h2 : decide (∃ u v : Fin (26 : ℕ), x1.Adj u v ∧ true = true ∧ true = true) = true :=
      decide_eq_true ⟨(0 : Fin (26 : ℕ)), (13 : Fin (26 : ℕ)), hAdj013, rfl, rfl⟩
    rw [h2, Bool.or_true]
  have hOutLt : x3.output < (26 : ℕ) + x3.size := by
    by_contra hge
    have hge : (26 : ℕ) + x3.size ≤ x3.output := Nat.le_of_not_lt hge
    have hev : (x3.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).getD x3.output false = true := hTrue
    have hl : (x3.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).length = (26 : ℕ) + x3.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (x3.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).getD x3.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : (26 : ℕ) ≤ x3.output := by
    by_contra hlt
    have hlt : x3.output < (26 : ℕ) := Nat.lt_of_not_ge hlt
    let w0 : Fin (26 : ℕ) := ⟨x3.output, hlt⟩
    let fS : Fin (26 : ℕ) → Bool := fun i => decide (i = w0)
    have hCfS : x3.eval (List.ofFn fS) = false := by
      rw [hFunEq fS]
      change (decide (∃ a ∈ (∅ : Finset (Fin (26 : ℕ))), fS a = true) ||
        decide (∃ u v : Fin (26 : ℕ), x1.Adj u v ∧ fS u = true ∧ fS v = true)) = false
      have h1 : decide (∃ a ∈ (∅ : Finset (Fin (26 : ℕ))), fS a = true) = false :=
        decide_eq_false (by rintro ⟨a, ha, _⟩; exact Finset.notMem_empty a ha)
      have h2 : decide (∃ u v : Fin (26 : ℕ), x1.Adj u v ∧ fS u = true ∧ fS v = true) = false :=
        decide_eq_false (by
          rintro ⟨p, q, hpq, hp, hq⟩
          have hpw : p = w0 := of_decide_eq_true hp
          have hqw : q = w0 := of_decide_eq_true hq
          rw [hpw, hqw] at hpq
          exact x1.ne_of_adj hpq rfl)
      rw [h1, h2]
      rfl
    have hev : (x3.gates.foldl step (List.ofFn fS)).getD x3.output false = false := hCfS
    rw [hPref x3.gates (List.ofFn fS) x3.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  have hkLt : x3.output - (26 : ℕ) < x3.gates.length := by
    change x3.output < (26 : ℕ) + x3.gates.length at hOutLt
    omega
  have hgaOut : PEqualNP.MetaComplexity.NestedCover.gateAt x3 (x3.output - (26 : ℕ)) = x3.gates[x3.output - (26 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases hL.1.1 (x3.gates[x3.output - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt) with hAnd | hOr
  · exact @hOutAnd x1 x2 x3 c m hEqG hL hTF hSz ⟨hOutGe, hkLt, by rw [hgaOut]; exact hAnd⟩ hULe hCent hJ hm hUGe hGe10 hSum hDeg hcMin hcLe
  · exact @hOutOr x1 x2 x3 c m hEqG hL hTF hSz ⟨hOutGe, hkLt, by rw [hgaOut]; exact hOr⟩ hULe hCent hJ hm hUGe hGe10 hSum hDeg hcMin hcLe
