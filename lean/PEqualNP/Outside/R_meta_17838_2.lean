import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17838_2
    (hOutAnd :
      ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
        PEqualNP.TopForm.IsLeastAO x1 x3 →
        PEqualNP.TopForm.TopForm x1 x3 →
        (26 : ℕ) ≤ x3.output ∧ x3.output + (1 : ℕ) = (26 : ℕ) + x3.size →
        PEqualNP.ReadTwo.isAnd x3 (x3.output - (26 : ℕ)) →
        x3.size ≤ (64 : ℕ) →
        ∀ x8 < x3.size,
          (∀ x10 < x8, (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ x14 ∈ PEqualNP.TopForm.side x3 x10 (0 : Fin (2 : ℕ)), ∀ x16 ∈ PEqualNP.TopForm.side x3 x10 (1 : Fin (2 : ℕ)), x1.Adj x14 x16) →
          (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8).op = PEqualNP.CircuitLowerBounds.GateOp.and →
          ∀ (x12 x13 : Finset (Fin (26 : ℕ))),
            x12 = PEqualNP.TopForm.side x3 x8 (0 : Fin (2 : ℕ)) →
            x13 = PEqualNP.TopForm.side x3 x8 (1 : Fin (2 : ℕ)) →
            (2 : ℕ) ≤ x12.card →
            (2 : ℕ) ≤ x13.card →
            False)
    (hOutOr :
      ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
        PEqualNP.TopForm.IsLeastAO x1 x3 →
        PEqualNP.TopForm.TopForm x1 x3 →
        (26 : ℕ) ≤ x3.output ∧ x3.output + (1 : ℕ) = (26 : ℕ) + x3.size →
        PEqualNP.ReadTwo.isOr x3 (x3.output - (26 : ℕ)) →
        x3.size ≤ (64 : ℕ) →
        ∀ x8 < x3.size,
          (∀ x10 < x8, (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ x14 ∈ PEqualNP.TopForm.side x3 x10 (0 : Fin (2 : ℕ)), ∀ x16 ∈ PEqualNP.TopForm.side x3 x10 (1 : Fin (2 : ℕ)), x1.Adj x14 x16) →
          (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8).op = PEqualNP.CircuitLowerBounds.GateOp.and →
          ∀ (x12 x13 : Finset (Fin (26 : ℕ))),
            x12 = PEqualNP.TopForm.side x3 x8 (0 : Fin (2 : ℕ)) →
            x13 = PEqualNP.TopForm.side x3 x8 (1 : Fin (2 : ℕ)) →
            (2 : ℕ) ≤ x12.card →
            (2 : ℕ) ≤ x13.card →
            False) :
    ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [x2 : DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit), (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) → PEqualNP.TopForm.IsLeastAO x1 x3 → PEqualNP.TopForm.TopForm x1 x3 → x3.size ≤ (64 : ℕ) → ∀ x8 < x3.size, (∀ x10 < x8, (fun (x12 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x12).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ x14 ∈ PEqualNP.TopForm.side x3 x12 (0 : Fin (2 : ℕ)), ∀ x16 ∈ PEqualNP.TopForm.side x3 x12 (1 : Fin (2 : ℕ)), x1.Adj x14 x16) x10) → (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ (x12 x13 : Finset (Fin (26 : ℕ))), x12 = PEqualNP.TopForm.side x3 x8 (0 : Fin (2 : ℕ)) → x13 = PEqualNP.TopForm.side x3 x8 (1 : Fin (2 : ℕ)) → x12.card ≤ (1 : ℕ) ∨ x13.card ≤ (1 : ℕ) := by
  intro x1 x2 C hx1 hLeast hTF hSz x8 hx8Lt hPrev hAnd8 x12 x13 hx12 hx13
  by_contra hBoth
  have hS0 : (2 : ℕ) ≤ x12.card := by
    have h1 : ¬x12.card ≤ (1 : ℕ) := fun h => hBoth (Or.inl h)
    omega
  have hS1 : (2 : ℕ) ≤ x13.card := by
    have h1 : ¬x13.card ≤ (1 : ℕ) := fun h => hBoth (Or.inr h)
    omega
  have hAO2 : PEqualNP.TopForm.IsAO2 (26 : ℕ) C := hLeast.1
  have hFun : PEqualNP.MetaComplexity.circuitFun (26 : ℕ) C = PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ := hLeast.2.1
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
  have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool),
      (gs.foldl step s).length = s.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s; rw [List.foldl_nil, List.length_nil, Nat.add_zero]
    | append_singleton gs g ih =>
      intro s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).length = s.length + (gs ++ [g]).length
      rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, ih s]
      omega
  have hPref : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
      i < s.length → (gs.foldl step s).getD i false = s.getD i false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s i _; rw [List.foldl_nil]
    | append_singleton gs g ih =>
      intro s i hi
      have hl : (gs.foldl step s).length = s.length + gs.length := hLen gs s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).getD i false = s.getD i false
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih s i hi
  have hEvalGraph : ∀ (f : Fin (26 : ℕ) → Bool),
      C.eval (List.ofFn f) = PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ f := fun f => congrFun hFun f
  have hAdj013 : x1.Adj (0 : Fin (26 : ℕ)) (13 : Fin (26 : ℕ)) := by
    rw [hx1]
    exact ⟨by decide, Or.inl (by decide)⟩
  have hTrue : C.eval (List.ofFn (fun (_ : Fin (26 : ℕ)) => true)) = true := by
    rw [hEvalGraph (fun _ => true)]
    change (decide (∃ a ∈ (∅ : Finset (Fin (26 : ℕ))), true = true) ||
      decide (∃ u v : Fin (26 : ℕ), x1.Adj u v ∧ true = true ∧ true = true)) = true
    have h2 : decide (∃ u v : Fin (26 : ℕ), x1.Adj u v ∧ true = true ∧ true = true) = true :=
      decide_eq_true ⟨(0 : Fin (26 : ℕ)), (13 : Fin (26 : ℕ)), hAdj013, rfl, rfl⟩
    rw [h2, Bool.or_true]
  have hOutLt : C.output < (26 : ℕ) + C.size := by
    by_contra hge
    have hge : (26 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).getD C.output false = true := hTrue
    have hl : (C.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).length = (26 : ℕ) + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : (26 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (26 : ℕ) := Nat.lt_of_not_ge hlt
    let w0 : Fin (26 : ℕ) := ⟨C.output, hlt⟩
    let fS : Fin (26 : ℕ) → Bool := fun i => decide (i = w0)
    have hGraphF : PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ fS = false := by
      change (decide (∃ a ∈ (∅ : Finset (Fin (26 : ℕ))), fS a = true) || decide (∃ u v, x1.Adj u v ∧ fS u = true ∧ fS v = true)) = false
      refine Bool.or_eq_false_iff.mpr ⟨decide_eq_false ?_, decide_eq_false ?_⟩
      · rintro ⟨a, ha, _⟩; exact Finset.notMem_empty a ha
      · rintro ⟨u, v, hadj, hu, hv⟩
        have huw : u = w0 := of_decide_eq_true hu
        have hvw : v = w0 := of_decide_eq_true hv
        rw [huw, hvw] at hadj
        exact x1.loopless.irrefl w0 hadj
    have hev : (C.gates.foldl step (List.ofFn fS)).getD C.output false = false := by
      change C.eval (List.ofFn fS) = false
      rw [hEvalGraph fS, hGraphF]
    rw [hPref C.gates (List.ofFn fS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  let k : ℕ := C.output - (26 : ℕ) + (1 : ℕ)
  have hkLe : k ≤ C.gates.length := by
    change C.output < (26 : ℕ) + C.gates.length at hOutLt
    dsimp only [k]
    omega
  let C' : PEqualNP.CircuitLowerBounds.Circuit := { gates := C.gates.take k, output := C.output }
  have hC'Len : C'.gates.length = k := by
    change (C.gates.take k).length = k
    rw [List.length_take]
    exact Nat.min_eq_left hkLe
  have hC'AO2 : PEqualNP.TopForm.IsAO2 (26 : ℕ) C' := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact hAO2.1 g (List.mem_of_mem_take hg)
    · intro j hj i hi
      have hjk : j < k := by rw [hC'Len] at hj; exact hj
      have hjC : j < C.gates.length := Nat.lt_of_lt_of_le hjk hkLe
      have hgaEq : PEqualNP.MetaComplexity.NestedCover.gateAt C' j = PEqualNP.MetaComplexity.NestedCover.gateAt C j := by
        change (C.gates.take k).getD j _ = C.gates.getD j _
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hjC, List.getElem_take]
      rw [hgaEq] at hi
      exact hAO2.2.1 j hjC i hi
    · intro g hg
      exact hAO2.2.2 g (List.mem_of_mem_take hg)
  have hC'Fun : PEqualNP.MetaComplexity.circuitFun (26 : ℕ) C' = PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ := by
    rw [← hFun]
    funext f
    change ((C.gates.take k).foldl step (List.ofFn f)).getD C.output false =
      (C.gates.foldl step (List.ofFn f)).getD C.output false
    have hl : ((C.gates.take k).foldl step (List.ofFn f)).length = (26 : ℕ) + k := by
      rw [hLen, List.length_ofFn, List.length_take, Nat.min_eq_left hkLe]
    have hR : C.gates.foldl step (List.ofFn f) =
        (C.gates.drop k).foldl step ((C.gates.take k).foldl step (List.ofFn f)) := by
      rw [← List.foldl_append, List.take_append_drop]
    rw [hR]
    exact (hPref (C.gates.drop k) ((C.gates.take k).foldl step (List.ofFn f)) C.output (by rw [hl]; dsimp only [k]; omega)).symm
  have hSizeLe : C.size ≤ C'.size := hLeast.2.2 C' hC'AO2 hC'Fun
  have hOutEq : C.output + (1 : ℕ) = (26 : ℕ) + C.size := by
    change C.gates.length ≤ C'.gates.length at hSizeLe
    rw [hC'Len] at hSizeLe
    change C.output + (1 : ℕ) = (26 : ℕ) + C.gates.length
    dsimp only [k] at hSizeLe hkLe
    omega
  have hkLt : C.output - (26 : ℕ) < C.gates.length := by
    change C.output < (26 : ℕ) + C.gates.length at hOutLt
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (26 : ℕ)) = C.gates[C.output - (26 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases hAO2.1 (C.gates[C.output - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt) with hAnd | hOr
  · exact @hOutAnd x1 x2 C hx1 hLeast hTF ⟨hOutGe, hOutEq⟩ ⟨hkLt, by rw [hga]; exact hAnd⟩ hSz x8 hx8Lt hPrev hAnd8 x12 x13 hx12 hx13 hS0 hS1
  · exact @hOutOr x1 x2 C hx1 hLeast hTF ⟨hOutGe, hOutEq⟩ ⟨hkLt, by rw [hga]; exact hOr⟩ hSz x8 hx8Lt hPrev hAnd8 x12 x13 hx12 hx13 hS0 hS1
