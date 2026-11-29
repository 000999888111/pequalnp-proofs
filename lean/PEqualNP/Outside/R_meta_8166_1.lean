import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8166_1
    (hMono :
      ∀ (x1 : ℕ) (x3 x4 : SimpleGraph (Fin x1)) [x5 : DecidableRel x4.Adj] (x6 : Fin x1) (C : PEqualNP.CircuitLowerBounds.Circuit),
        (∀ (x7 : Fin x1), (x3.neighborSet x7).ncard = (0 : ℕ) ∨ (x3.neighborSet x7).ncard = (3 : ℕ)) →
        (x3.neighborSet x6).ncard = (3 : ℕ) →
        (∀ (x9 : Fin x1) (x10 : x3.Walk x9 x9), x10.IsCycle → (7 : ℕ) ≤ x10.length) →
        x4 = x3.deleteEdges (x3.incidenceSet x6) →
        have x11 : (Fin x1 → Bool) → Bool := PEqualNP.MetaComplexity.NestedCover.graphFun x4 ∅;
        have x12 : Fin x1 → Fin x1 → Fin x1 → Bool := fun (x12 x13 x14 : Fin x1) => Decidable.decide ((x4.Adj x12 x14 ∨ x4.Adj x13 x14) ∧ x14 ≠ x12 ∧ x14 ≠ x13);
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 C →
        PEqualNP.MetaComplexity.Monotone2 C →
        x1 ≤ C.output ∧ C.output < x1 + C.size →
        PEqualNP.MetaComplexity.circuitFun x1 C = x11 →
        (∀ (x15 : Finset (Fin x1)), (∀ (x16 x17 : Fin x1), x4.Adj x16 x17 → x16 ∈ x15 ∨ x17 ∈ x15) → C.size + (1 : ℕ) < x4.edgeSet.ncard + x15.card) →
        (∀ (x16 x17 : Fin x1), x16 = x17 ∨ x4.Adj x16 x17 → x11 (x12 x16 x17) = Bool.false) →
        ∃ (x17 : PEqualNP.MetaComplexity.DMFormula x1), x17.leaves ≤ C.size + (1 : ℕ) ∧ ∀ (x18 : Fin x1 → Bool), ((∃ (x19 : Fin x1) (x20 : Fin x1), x4.Adj x19 x20 ∧ x18 = PEqualNP.EdgeOwnership.pairInput x19 x20) ∨ ∃ (x19 : Fin x1) (x20 : Fin x1), (x19 = x20 ∨ x4.Adj x19 x20) ∧ x18 = x12 x19 x20) → PEqualNP.MetaComplexity.DMFormula.rec (fun (x20 : Fin x1) (x21 : Bool) => x18 x20) (fun (x20 x21 : PEqualNP.MetaComplexity.DMFormula x1) (x22 x23 : Bool) => x22 && x23) (fun (x20 x21 : PEqualNP.MetaComplexity.DMFormula x1) (x22 x23 : Bool) => x22 || x23) x17 = x11 x18)
    (hHasNot :
      ∀ (x1 : ℕ) (x3 x4 : SimpleGraph (Fin x1)) [x5 : DecidableRel x4.Adj] (x6 : Fin x1) (C : PEqualNP.CircuitLowerBounds.Circuit),
        (∀ (x7 : Fin x1), (x3.neighborSet x7).ncard = (0 : ℕ) ∨ (x3.neighborSet x7).ncard = (3 : ℕ)) →
        (x3.neighborSet x6).ncard = (3 : ℕ) →
        (∀ (x9 : Fin x1) (x10 : x3.Walk x9 x9), x10.IsCycle → (7 : ℕ) ≤ x10.length) →
        x4 = x3.deleteEdges (x3.incidenceSet x6) →
        have x11 : (Fin x1 → Bool) → Bool := PEqualNP.MetaComplexity.NestedCover.graphFun x4 ∅;
        have x12 : Fin x1 → Fin x1 → Fin x1 → Bool := fun (x12 x13 x14 : Fin x1) => Decidable.decide ((x4.Adj x12 x14 ∨ x4.Adj x13 x14) ∧ x14 ≠ x12 ∧ x14 ≠ x13);
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 C →
        (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
        x1 ≤ C.output ∧ C.output < x1 + C.size →
        PEqualNP.MetaComplexity.circuitFun x1 C = x11 →
        (∀ (x15 : Finset (Fin x1)), (∀ (x16 x17 : Fin x1), x4.Adj x16 x17 → x16 ∈ x15 ∨ x17 ∈ x15) → C.size + (1 : ℕ) < x4.edgeSet.ncard + x15.card) →
        (∀ (x16 x17 : Fin x1), x16 = x17 ∨ x4.Adj x16 x17 → x11 (x12 x16 x17) = Bool.false) →
        ∃ (x17 : PEqualNP.MetaComplexity.DMFormula x1), x17.leaves ≤ C.size + (1 : ℕ) ∧ ∀ (x18 : Fin x1 → Bool), ((∃ (x19 : Fin x1) (x20 : Fin x1), x4.Adj x19 x20 ∧ x18 = PEqualNP.EdgeOwnership.pairInput x19 x20) ∨ ∃ (x19 : Fin x1) (x20 : Fin x1), (x19 = x20 ∨ x4.Adj x19 x20) ∧ x18 = x12 x19 x20) → PEqualNP.MetaComplexity.DMFormula.rec (fun (x20 : Fin x1) (x21 : Bool) => x18 x20) (fun (x20 x21 : PEqualNP.MetaComplexity.DMFormula x1) (x22 x23 : Bool) => x22 && x23) (fun (x20 x21 : PEqualNP.MetaComplexity.DMFormula x1) (x22 x23 : Bool) => x22 || x23) x17 = x11 x18) :
    ∀ (x1 x2 : ℕ) (x3 x4 : SimpleGraph (Fin x1)) [x5 : DecidableRel x4.Adj] (x6 : Fin x1),   (∀ (x7 : Fin x1), (x3.neighborSet x7).ncard = (0 : ℕ) ∨ (x3.neighborSet x7).ncard = (3 : ℕ)) →     (x3.neighborSet x6).ncard = (3 : ℕ) →       (∀ (x9 : Fin x1) (x10 : x3.Walk x9 x9), x10.IsCycle → (7 : ℕ) ≤ x10.length) →         x4 = x3.deleteEdges (x3.incidenceSet x6) →           have x11 : (Fin x1 → Bool) → Bool := PEqualNP.MetaComplexity.NestedCover.graphFun x4 ∅;           have x12 : Fin x1 → Fin x1 → Fin x1 → Bool := fun (x12 x13 x14 : Fin x1) => Decidable.decide ((x4.Adj x12 x14 ∨ x4.Adj x13 x14) ∧ x14 ≠ x12 ∧ x14 ≠ x13);           PEqualNP.MetaComplexity.HasCircuitSize x1 x11 x2 → (∀ (x14 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 x11 x14 → x2 ≤ x14) → (∀ (x15 : Finset (Fin x1)), (∀ (x16 x17 : Fin x1), x4.Adj x16 x17 → x16 ∈ x15 ∨ x17 ∈ x15) → x2 + (1 : ℕ) < x4.edgeSet.ncard + x15.card) → (∀ (x16 x17 : Fin x1), x16 = x17 ∨ x4.Adj x16 x17 → x11 (x12 x16 x17) = Bool.false) → ∃ (x17 : PEqualNP.MetaComplexity.DMFormula x1), x17.leaves ≤ x2 + (1 : ℕ) ∧ ∀ (x18 : Fin x1 → Bool), ((∃ (x19 : Fin x1) (x20 : Fin x1), x4.Adj x19 x20 ∧ x18 = PEqualNP.EdgeOwnership.pairInput x19 x20) ∨ ∃ (x19 : Fin x1) (x20 : Fin x1), (x19 = x20 ∨ x4.Adj x19 x20) ∧ x18 = x12 x19 x20) → PEqualNP.MetaComplexity.DMFormula.rec (fun (x20 : Fin x1) (x21 : Bool) => x18 x20) (fun (x20 x21 : PEqualNP.MetaComplexity.DMFormula x1) (x22 x23 : Bool) => x22 && x23) (fun (x20 x21 : PEqualNP.MetaComplexity.DMFormula x1) (x22 x23 : Bool) => x22 || x23) x17 = x11 x18 := by
  intro n s G3 G4 _ v6 hDeg3 hDegV6 hGirth hG4 x11 x12 hHCS hMinS hVC hFalse
  obtain ⟨C, hF2, hSzLe, hEval⟩ := hHCS
  have hFun : PEqualNP.MetaComplexity.circuitFun n C = x11 := funext hEval
  have hSzGe : s ≤ C.size := hMinS C.size ⟨C, hF2, le_rfl, hEval⟩
  have hSzEq : C.size = s := Nat.le_antisymm hSzLe hSzGe
  have hMinC : PEqualNP.MetaComplexity.IsMinimalCircuit n C := by
    refine ⟨hF2, ?_⟩
    intro D hDF2 hDFun
    have hD : s ≤ D.size := hMinS D.size ⟨D, hDF2, le_rfl, fun x => congrFun (hDFun.trans hFun) x⟩
    omega
  have hExEdge : ∃ u v : Fin n, G4.Adj u v := by
    have huNe : (G3.neighborSet v6).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨u, huMem⟩ := huNe
    have huAdj : G3.Adj v6 u := huMem
    have huNe6 : u ≠ v6 := (G3.ne_of_adj huAdj).symm
    have huDeg : (G3.neighborSet u).ncard = 3 := by
      rcases hDeg3 u with h0 | h3
      · have hpos : 0 < (G3.neighborSet u).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨v6, huAdj.symm⟩
        omega
      · exact h3
    obtain ⟨a, haMem, b, hbMem, hab⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (G3.neighborSet u).ncard)
    have hExV : ∃ v : Fin n, G3.Adj u v ∧ v ≠ v6 := by
      by_cases ha6 : a = v6
      · exact ⟨b, hbMem, fun hb6 => hab (ha6.trans hb6.symm)⟩
      · exact ⟨a, haMem, ha6⟩
    obtain ⟨v, huv3, hvNe6⟩ := hExV
    refine ⟨u, v, ?_⟩
    rw [hG4, SimpleGraph.deleteEdges_adj]
    refine ⟨huv3, ?_⟩
    intro hInc
    rcases Sym2.mem_iff.mp hInc.2 with h6u | h6v
    · exact huNe6 h6u.symm
    · exact hvNe6 h6v.symm
  obtain ⟨u0, v0, huv4⟩ := hExEdge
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
  let xuv : Fin n → Bool := fun i => decide (i = u0 ∨ i = v0)
  have hGuv : x11 xuv = true := by
    change (decide (∃ a ∈ (∅ : Finset (Fin n)), xuv a = true) ||
      decide (∃ p q, G4.Adj p q ∧ xuv p = true ∧ xuv q = true)) = true
    have hR : decide (∃ p q, G4.Adj p q ∧ xuv p = true ∧ xuv q = true) = true :=
      decide_eq_true ⟨u0, v0, huv4, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩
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
    let xS : Fin n → Bool := fun i => decide (i = w0)
    have hGS : x11 xS = false := by
      change (decide (∃ a ∈ (∅ : Finset (Fin n)), xS a = true) ||
        decide (∃ p q, G4.Adj p q ∧ xS p = true ∧ xS q = true)) = false
      have hL : decide (∃ a ∈ (∅ : Finset (Fin n)), xS a = true) = false :=
        decide_eq_false (by rintro ⟨_, ha, _⟩; exact Finset.notMem_empty _ ha)
      have hR : decide (∃ p q, G4.Adj p q ∧ xS p = true ∧ xS q = true) = false :=
        decide_eq_false (by
          rintro ⟨p, q, hpq, hp, hq⟩
          have hpw : p = w0 := of_decide_eq_true hp
          have hqw : q = w0 := of_decide_eq_true hq
          rw [hpw, hqw] at hpq
          exact G4.ne_of_adj hpq rfl)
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
  rw [← hSzEq] at hVC ⊢
  rcases Classical.em (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) with hNot | hNoNot
  · exact @hHasNot n G3 G4 _ v6 C hDeg3 hDegV6 hGirth hG4 hMinC hNot ⟨hOutGe, hOutLt⟩ hFun hVC hFalse
  · have hM2 : PEqualNP.MetaComplexity.Monotone2 C := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hF2 g hg
      refine ⟨?_, hlen⟩
      rcases hop with hAnd | hOr | hN
      · exact Or.inl hAnd
      · exact Or.inr hOr
      · exact False.elim (hNoNot ⟨g, hg, hN⟩)
    exact @hMono n G3 G4 _ v6 C hDeg3 hDegV6 hGirth hG4 hMinC hM2 ⟨hOutGe, hOutLt⟩ hFun hVC hFalse
