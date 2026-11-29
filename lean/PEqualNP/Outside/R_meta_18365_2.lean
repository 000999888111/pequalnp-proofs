import Mathlib.Data.Nat.BitIndices
import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18365_2
    (hOutAnd :
      let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))];
      have x2 : List ℕ := [(513 : ℕ), (1025 : ℕ), (18 : ℕ), (258 : ℕ), (36 : ℕ), (1028 : ℕ), (72 : ℕ), (136 : ℕ), (272 : ℕ), (1040 : ℕ), (288 : ℕ), (544 : ℕ), (192 : ℕ), (1088 : ℕ), (640 : ℕ), (768 : ℕ), (274 : ℕ), (200 : ℕ), (800 : ℕ), (1573 : ℕ), (1809 : ℕ), (1729 : ℕ), (1332 : ℕ)];
      ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        x3.size ≤ (21 : ℕ) →
        PEqualNP.TopForm.IsLeastAO x1 x3 →
        PEqualNP.TopForm.TopForm x1 x3 →
        (11 : ℕ) ≤ x3.output ∧ x3.output + (1 : ℕ) = (11 : ℕ) + x3.size →
        PEqualNP.ReadTwo.isAnd x3 (x3.output - (11 : ℕ)) →
        (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x3).card →
        have x8 : Finset (Sym2 (Fin (11 : ℕ))) := PEqualNP.TopForm.Ustar x1 x3;
        have x9 : ℕ := (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x3).card + (PEqualNP.TopForm.junk x1 x3).card + (PEqualNP.TopForm.orN x1 x3 \ PEqualNP.TopForm.lam x1 x3).card;
        (4 : ℕ) ≤ x9 →
        x8.card ≤ x9 →
        x9 < (2 : ℕ) * x8.card →
        x9 - x8.card ≤ (4 : ℕ) →
        ∀ (x14 : Finset (Fin (11 : ℕ))),
          PEqualNP.MetaComplexity.NestedCover.IsMinCover (x1.deleteEdges ↑x8) x14 →
          ∀ (x16 : List ℕ),
            List.Pairwise (fun (x17 x18 : ℕ) => x17 &&& x18 = (0 : ℕ)) x16 →
            (∀ x18 ∈ x16, x18 ∈ x2 ∧ ∀ (x20 : Fin (11 : ℕ)), x18.testBit ↑x20 = Bool.true → x20 ∉ x14) →
            (∃ x19 ∈ x16, x19.bitIndices.length ≠ (2 : ℕ)) →
            (List.map (fun (x20 : ℕ) => (x20.bitIndices.length + (1 : ℕ)) / (2 : ℕ)) x16).sum ≤ x9 - x8.card)
    (hOutOr :
      let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))];
      have x2 : List ℕ := [(513 : ℕ), (1025 : ℕ), (18 : ℕ), (258 : ℕ), (36 : ℕ), (1028 : ℕ), (72 : ℕ), (136 : ℕ), (272 : ℕ), (1040 : ℕ), (288 : ℕ), (544 : ℕ), (192 : ℕ), (1088 : ℕ), (640 : ℕ), (768 : ℕ), (274 : ℕ), (200 : ℕ), (800 : ℕ), (1573 : ℕ), (1809 : ℕ), (1729 : ℕ), (1332 : ℕ)];
      ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        x3.size ≤ (21 : ℕ) →
        PEqualNP.TopForm.IsLeastAO x1 x3 →
        PEqualNP.TopForm.TopForm x1 x3 →
        (11 : ℕ) ≤ x3.output ∧ x3.output + (1 : ℕ) = (11 : ℕ) + x3.size →
        PEqualNP.ReadTwo.isOr x3 (x3.output - (11 : ℕ)) →
        (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x3).card →
        have x8 : Finset (Sym2 (Fin (11 : ℕ))) := PEqualNP.TopForm.Ustar x1 x3;
        have x9 : ℕ := (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x3).card + (PEqualNP.TopForm.junk x1 x3).card + (PEqualNP.TopForm.orN x1 x3 \ PEqualNP.TopForm.lam x1 x3).card;
        (4 : ℕ) ≤ x9 →
        x8.card ≤ x9 →
        x9 < (2 : ℕ) * x8.card →
        x9 - x8.card ≤ (4 : ℕ) →
        ∀ (x14 : Finset (Fin (11 : ℕ))),
          PEqualNP.MetaComplexity.NestedCover.IsMinCover (x1.deleteEdges ↑x8) x14 →
          ∀ (x16 : List ℕ),
            List.Pairwise (fun (x17 x18 : ℕ) => x17 &&& x18 = (0 : ℕ)) x16 →
            (∀ x18 ∈ x16, x18 ∈ x2 ∧ ∀ (x20 : Fin (11 : ℕ)), x18.testBit ↑x20 = Bool.true → x20 ∉ x14) →
            (∃ x19 ∈ x16, x19.bitIndices.length ≠ (2 : ℕ)) →
            (List.map (fun (x20 : ℕ) => (x20.bitIndices.length + (1 : ℕ)) / (2 : ℕ)) x16).sum ≤ x9 - x8.card) :
    let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))]; have x2 : List ℕ := [(513 : ℕ), (1025 : ℕ), (18 : ℕ), (258 : ℕ), (36 : ℕ), (1028 : ℕ), (72 : ℕ), (136 : ℕ), (272 : ℕ), (1040 : ℕ), (288 : ℕ), (544 : ℕ), (192 : ℕ), (1088 : ℕ), (640 : ℕ), (768 : ℕ), (274 : ℕ), (200 : ℕ), (800 : ℕ), (1573 : ℕ), (1809 : ℕ), (1729 : ℕ), (1332 : ℕ)]; ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit),   x3.size ≤ (21 : ℕ) →     PEqualNP.TopForm.IsLeastAO x1 x3 →       PEqualNP.TopForm.TopForm x1 x3 →         (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x3).card →           have x8 : Finset (Sym2 (Fin (11 : ℕ))) := PEqualNP.TopForm.Ustar x1 x3;           have x9 : ℕ := (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x3).card + (PEqualNP.TopForm.junk x1 x3).card + (PEqualNP.TopForm.orN x1 x3 \ PEqualNP.TopForm.lam x1 x3).card;           (4 : ℕ) ≤ x9 → x8.card ≤ x9 → x9 < (2 : ℕ) * x8.card → x9 - x8.card ≤ (4 : ℕ) → ∀ (x14 : Finset (Fin (11 : ℕ))), PEqualNP.MetaComplexity.NestedCover.IsMinCover (x1.deleteEdges ↑x8) x14 → ∀ (x16 : List ℕ), List.Pairwise (fun (x17 x18 : ℕ) => x17 &&& x18 = (0 : ℕ)) x16 → (∀ x18 ∈ x16, x18 ∈ x2 ∧ ∀ (x20 : Fin (11 : ℕ)), x18.testBit ↑x20 = Bool.true → x20 ∉ x14) → (∃ x19 ∈ x16, x19.bitIndices.length ≠ (2 : ℕ)) → (List.map (fun (x20 : ℕ) => (x20.bitIndices.length + (1 : ℕ)) / (2 : ℕ)) x16).sum ≤ x9 - x8.card := by
  intro x1 x2 C hSz hLeast hTF hJunk x8 x9 h9ge h8le h9lt hDiff x14 hMin x16 hPW hMem hEx
  have hAO2 : PEqualNP.TopForm.IsAO2 (11 : ℕ) C := hLeast.1
  have hFun : PEqualNP.MetaComplexity.circuitFun (11 : ℕ) C = PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ := hLeast.2.1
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
      C.eval (List.ofFn f) = PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ f := fun f => congrFun hFun f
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
    have hGraphF : PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ fS = false := by
      change (decide (∃ a ∈ (∅ : Finset (Fin (11 : ℕ))), fS a = true) || decide (∃ u v, x1.Adj u v ∧ fS u = true ∧ fS v = true)) = false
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
  have hC'Fun : PEqualNP.MetaComplexity.circuitFun (11 : ℕ) C' = PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ := by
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
  · exact hOutAnd C hSz hLeast hTF ⟨hOutGe, hOutEq⟩ ⟨hkLt, by rw [hga]; exact hAnd⟩ hJunk h9ge h8le h9lt hDiff x14 hMin x16 hPW hMem hEx
  · exact hOutOr C hSz hLeast hTF ⟨hOutGe, hOutEq⟩ ⟨hkLt, by rw [hga]; exact hOr⟩ hJunk h9ge h8le h9lt hDiff x14 hMin x16 hPW hMem hEx
