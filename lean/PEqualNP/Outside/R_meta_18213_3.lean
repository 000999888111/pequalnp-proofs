import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18213_3
    (hOutAnd :
      have x1 : ℕ := (11 : ℕ);
      let x2 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) (List.map (fun (x2 : ℕ) => (x2 / (11 : ℕ), x2 % (11 : ℕ))) [(9 : ℕ), (10 : ℕ), (15 : ℕ), (19 : ℕ), (27 : ℕ), (32 : ℕ), (39 : ℕ), (40 : ℕ), (52 : ℕ), (54 : ℕ), (63 : ℕ), (64 : ℕ), (73 : ℕ), (76 : ℕ), (86 : ℕ), (97 : ℕ)]);
      ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 : ℕ),
        PEqualNP.TopForm.IsLeastAO x2 x3 →
        PEqualNP.TopForm.TopForm x2 x3 →
        (11 : ℕ) ≤ x3.output ∧ x3.output + (1 : ℕ) = (11 : ℕ) + x3.size →
        PEqualNP.ReadTwo.isAnd x3 (x3.output - (11 : ℕ)) →
        x3.size ≤ (20 : ℕ) →
        x4 ∈ PEqualNP.TopForm.junk x2 x3 →
        x5 ∈ PEqualNP.TopForm.junk x2 x3 →
        x4 < x5 →
        (2 : ℕ) * (PEqualNP.TopForm.centreless x2 x3).card + (PEqualNP.TopForm.junk x2 x3).card + (PEqualNP.TopForm.orN x2 x3 \ PEqualNP.TopForm.lam x2 x3).card < (2 : ℕ) * (PEqualNP.TopForm.Ustar x2 x3).card →
        (∀ x14 ∈ [x4, x5], ∀ (x16 : Fin x1 → Bool), PEqualNP.ReadTwo.wval x3 x16 (x1 + x14) = Bool.true ↔ ∀ (x17 : Fin (2 : ℕ)), (∃ x18 ∈ PEqualNP.TopForm.side x3 x14 x17, x16 x18 = Bool.true) ∨ x14 = x5 ∧ PEqualNP.CleanedNonEdge.OrReaches x1 x3 (PEqualNP.TopForm.opnd x3 x14 x17) x4 ∧ PEqualNP.ReadTwo.wval x3 x16 (x1 + x4) = Bool.true) →
        ∃ (x15 : Fin (11 : ℕ)),
          ↑x15 < (4 : ℕ) ∧
            have x16 : ℕ → Prop := fun (x16 : ℕ) => ∃ x17 < (11 : ℕ) + x16, ∀ (x18 : Fin (11 : ℕ) → Bool), x18 x15 = Bool.false → PEqualNP.ReadTwo.wval x3 x18 ((11 : ℕ) + x16) = PEqualNP.ReadTwo.wval x3 x18 x17;
            ∃ (x17 : ℕ) (x18 : ℕ) (x19 : ℕ), x17 < x18 ∧ x18 < x19 ∧ x19 < x3.size ∧ x16 x17 ∧ x16 x18 ∧ x16 x19)
    (hOutOr :
      have x1 : ℕ := (11 : ℕ);
      let x2 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) (List.map (fun (x2 : ℕ) => (x2 / (11 : ℕ), x2 % (11 : ℕ))) [(9 : ℕ), (10 : ℕ), (15 : ℕ), (19 : ℕ), (27 : ℕ), (32 : ℕ), (39 : ℕ), (40 : ℕ), (52 : ℕ), (54 : ℕ), (63 : ℕ), (64 : ℕ), (73 : ℕ), (76 : ℕ), (86 : ℕ), (97 : ℕ)]);
      ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 : ℕ),
        PEqualNP.TopForm.IsLeastAO x2 x3 →
        PEqualNP.TopForm.TopForm x2 x3 →
        (11 : ℕ) ≤ x3.output ∧ x3.output + (1 : ℕ) = (11 : ℕ) + x3.size →
        PEqualNP.ReadTwo.isOr x3 (x3.output - (11 : ℕ)) →
        x3.size ≤ (20 : ℕ) →
        x4 ∈ PEqualNP.TopForm.junk x2 x3 →
        x5 ∈ PEqualNP.TopForm.junk x2 x3 →
        x4 < x5 →
        (2 : ℕ) * (PEqualNP.TopForm.centreless x2 x3).card + (PEqualNP.TopForm.junk x2 x3).card + (PEqualNP.TopForm.orN x2 x3 \ PEqualNP.TopForm.lam x2 x3).card < (2 : ℕ) * (PEqualNP.TopForm.Ustar x2 x3).card →
        (∀ x14 ∈ [x4, x5], ∀ (x16 : Fin x1 → Bool), PEqualNP.ReadTwo.wval x3 x16 (x1 + x14) = Bool.true ↔ ∀ (x17 : Fin (2 : ℕ)), (∃ x18 ∈ PEqualNP.TopForm.side x3 x14 x17, x16 x18 = Bool.true) ∨ x14 = x5 ∧ PEqualNP.CleanedNonEdge.OrReaches x1 x3 (PEqualNP.TopForm.opnd x3 x14 x17) x4 ∧ PEqualNP.ReadTwo.wval x3 x16 (x1 + x4) = Bool.true) →
        ∃ (x15 : Fin (11 : ℕ)),
          ↑x15 < (4 : ℕ) ∧
            have x16 : ℕ → Prop := fun (x16 : ℕ) => ∃ x17 < (11 : ℕ) + x16, ∀ (x18 : Fin (11 : ℕ) → Bool), x18 x15 = Bool.false → PEqualNP.ReadTwo.wval x3 x18 ((11 : ℕ) + x16) = PEqualNP.ReadTwo.wval x3 x18 x17;
            ∃ (x17 : ℕ) (x18 : ℕ) (x19 : ℕ), x17 < x18 ∧ x18 < x19 ∧ x19 < x3.size ∧ x16 x17 ∧ x16 x18 ∧ x16 x19) :
    have x1 : ℕ := (11 : ℕ); let x2 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) (List.map (fun (x2 : ℕ) => (x2 / (11 : ℕ), x2 % (11 : ℕ))) [(9 : ℕ), (10 : ℕ), (15 : ℕ), (19 : ℕ), (27 : ℕ), (32 : ℕ), (39 : ℕ), (40 : ℕ), (52 : ℕ), (54 : ℕ), (63 : ℕ), (64 : ℕ), (73 : ℕ), (76 : ℕ), (86 : ℕ), (97 : ℕ)]); ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 : ℕ),   PEqualNP.TopForm.IsLeastAO x2 x3 →     PEqualNP.TopForm.TopForm x2 x3 →       x3.size ≤ (21 : ℕ) →         x3.size ≤ (20 : ℕ) →           x4 ∈ PEqualNP.TopForm.junk x2 x3 →             x5 ∈ PEqualNP.TopForm.junk x2 x3 →               x4 < x5 →                 (2 : ℕ) * (PEqualNP.TopForm.centreless x2 x3).card + (PEqualNP.TopForm.junk x2 x3).card + (PEqualNP.TopForm.orN x2 x3 \ PEqualNP.TopForm.lam x2 x3).card < (2 : ℕ) * (PEqualNP.TopForm.Ustar x2 x3).card →                   (∀ x14 ∈ [x4, x5], ∀ (x16 : Fin x1 → Bool), PEqualNP.ReadTwo.wval x3 x16 (x1 + x14) = Bool.true ↔ ∀ (x17 : Fin (2 : ℕ)), (∃ x18 ∈ PEqualNP.TopForm.side x3 x14 x17, x16 x18 = Bool.true) ∨ x14 = x5 ∧ PEqualNP.CleanedNonEdge.OrReaches x1 x3 (PEqualNP.TopForm.opnd x3 x14 x17) x4 ∧ PEqualNP.ReadTwo.wval x3 x16 (x1 + x4) = Bool.true) →                     ∃ (x15 : Fin (11 : ℕ)),                       ↑x15 < (4 : ℕ) ∧                         have x16 : ℕ → Prop := fun (x16 : ℕ) => ∃ x17 < (11 : ℕ) + x16, ∀ (x18 : Fin (11 : ℕ) → Bool), x18 x15 = Bool.false → PEqualNP.ReadTwo.wval x3 x18 ((11 : ℕ) + x16) = PEqualNP.ReadTwo.wval x3 x18 x17;                         ∃ (x17 : ℕ) (x18 : ℕ) (x19 : ℕ), x17 < x18 ∧ x18 < x19 ∧ x19 < x3.size ∧ x16 x17 ∧ x16 x18 ∧ x16 x19 := by
  intro x1 x2 C x4 x5 hLeast hTF _ hSz20 hx4 hx5 hx45 hCharge hChar
  have hAO2 : PEqualNP.TopForm.IsAO2 (11 : ℕ) C := hLeast.1
  have hFun : PEqualNP.MetaComplexity.circuitFun (11 : ℕ) C = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ := hLeast.2.1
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
  have hEvalGraph : ∀ (f : Fin (11 : ℕ) → Bool),
      C.eval (List.ofFn f) = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ f := fun f => congrFun hFun f
  have hTrue : C.eval (List.ofFn (fun (_ : Fin (11 : ℕ)) => true)) = true := by
    rw [hEvalGraph (fun _ => true)]
    decide
  have hOutLt : C.output < (11 : ℕ) + C.size := by
    by_contra hge
    have hge : (11 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn (fun (_ : Fin (11 : ℕ)) => true))).getD C.output false = true := hTrue
    have hl : (C.gates.foldl step (List.ofFn (fun (_ : Fin (11 : ℕ)) => true))).length = (11 : ℕ) + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn (fun (_ : Fin (11 : ℕ)) => true))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : (11 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (11 : ℕ) := Nat.lt_of_not_ge hlt
    let w0 : Fin (11 : ℕ) := ⟨C.output, hlt⟩
    let fS : Fin (11 : ℕ) → Bool := fun i => decide (i = w0)
    have hGraphF : PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ fS = false := by
      change (decide (∃ a ∈ (∅ : Finset (Fin (11 : ℕ))), fS a = true) || decide (∃ u v, x2.Adj u v ∧ fS u = true ∧ fS v = true)) = false
      refine Bool.or_eq_false_iff.mpr ⟨decide_eq_false ?_, decide_eq_false ?_⟩
      · rintro ⟨a, ha, _⟩; exact Finset.notMem_empty a ha
      · rintro ⟨u, v, hadj, hu, hv⟩
        have huw : u = w0 := of_decide_eq_true hu
        have hvw : v = w0 := of_decide_eq_true hv
        rw [huw, hvw] at hadj
        exact x2.loopless.irrefl w0 hadj
    have hev : (C.gates.foldl step (List.ofFn fS)).getD C.output false = false := by
      change C.eval (List.ofFn fS) = false
      rw [hEvalGraph fS, hGraphF]
    rw [hPref C.gates (List.ofFn fS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  let k : ℕ := C.output - (11 : ℕ) + (1 : ℕ)
  have hkLe : k ≤ C.gates.length := by
    change C.output < (11 : ℕ) + C.gates.length at hOutLt
    dsimp only [k]
    omega
  let C' : PEqualNP.CircuitLowerBounds.Circuit := { gates := C.gates.take k, output := C.output }
  have hC'Len : C'.gates.length = k := by
    change (C.gates.take k).length = k
    rw [List.length_take]
    exact Nat.min_eq_left hkLe
  have hC'AO2 : PEqualNP.TopForm.IsAO2 (11 : ℕ) C' := by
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
  have hC'Fun : PEqualNP.MetaComplexity.circuitFun (11 : ℕ) C' = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ := by
    rw [← hFun]
    funext f
    change ((C.gates.take k).foldl step (List.ofFn f)).getD C.output false =
      (C.gates.foldl step (List.ofFn f)).getD C.output false
    have hl : ((C.gates.take k).foldl step (List.ofFn f)).length = (11 : ℕ) + k := by
      rw [hLen, List.length_ofFn, List.length_take, Nat.min_eq_left hkLe]
    have hR : C.gates.foldl step (List.ofFn f) =
        (C.gates.drop k).foldl step ((C.gates.take k).foldl step (List.ofFn f)) := by
      rw [← List.foldl_append, List.take_append_drop]
    rw [hR]
    exact (hPref (C.gates.drop k) ((C.gates.take k).foldl step (List.ofFn f)) C.output (by rw [hl]; dsimp only [k]; omega)).symm
  have hSizeLe : C.size ≤ C'.size := hLeast.2.2 C' hC'AO2 hC'Fun
  have hOutEq : C.output + (1 : ℕ) = (11 : ℕ) + C.size := by
    change C.gates.length ≤ C'.gates.length at hSizeLe
    rw [hC'Len] at hSizeLe
    change C.output + (1 : ℕ) = (11 : ℕ) + C.gates.length
    dsimp only [k] at hSizeLe hkLe
    omega
  have hkLt : C.output - (11 : ℕ) < C.gates.length := by
    change C.output < (11 : ℕ) + C.gates.length at hOutLt
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (11 : ℕ)) = C.gates[C.output - (11 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases hAO2.1 (C.gates[C.output - (11 : ℕ)]'hkLt) (List.getElem_mem hkLt) with hAnd | hOr
  · exact hOutAnd C x4 x5 hLeast hTF ⟨hOutGe, hOutEq⟩ ⟨hkLt, by rw [hga]; exact hAnd⟩ hSz20 hx4 hx5 hx45 hCharge hChar
  · exact hOutOr C x4 x5 hLeast hTF ⟨hOutGe, hOutEq⟩ ⟨hkLt, by rw [hga]; exact hOr⟩ hSz20 hx4 hx5 hx45 hCharge hChar
