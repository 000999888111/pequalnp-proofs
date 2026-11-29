import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_7806_2
    (hMono :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),
        (∀ x6 ∉ x4, (x2.neighborSet x6).ncard = (3 : ℕ)) →
        (∀ (x7 : Fin x1) (x8 : x2.Walk x7 x7), x8.IsCycle → (7 : ℕ) ≤ x8.length) →
        (∀ (x8 x9 : Fin x1), x2.Adj x8 x9 → x8 ∉ x4) →
        (∃ (x9 : Fin x1) (x10 : Fin x1), x2.Adj x9 x10) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →
        PEqualNP.MetaComplexity.Monotone2 x5 →
        x1 ≤ x5.output ∧ x5.output + (1 : ℕ) = x1 + x5.size →
        PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →
        (∀ x12 ∉ x4,
          have x14 : List PEqualNP.CircuitLowerBounds.Gate := List.filter (fun (x14 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x14.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x14.inputs).contains ↑x12) x5.gates;
          x14.length ≤ (3 : ℕ) ∧ (x14.length = (3 : ℕ) → ∀ x16 ∈ x14, x16.op = PEqualNP.CircuitLowerBounds.GateOp.or)) →
        ∀ (x13 x14 : Fin x1),
          x2.Adj x13 x14 →
          (List.filter (fun (x15 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x15.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x15.inputs).contains ↑x13) x5.gates).length ≤ (2 : ℕ) →
          (List.filter (fun (x15 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x15.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x15.inputs).contains ↑x14) x5.gates).length ≤ (2 : ℕ) →
          ∃ x14 ∉ x4, ∃ (x15 : ℕ), x15 + (4 : ℕ) ≤ x5.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x16 : Fin x1 → Bool) => PEqualNP.MetaComplexity.circuitFun x1 x5 (Function.update x16 x14 Bool.false)) x15)
    (hHasNot :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),
        (∀ x6 ∉ x4, (x2.neighborSet x6).ncard = (3 : ℕ)) →
        (∀ (x7 : Fin x1) (x8 : x2.Walk x7 x7), x8.IsCycle → (7 : ℕ) ≤ x8.length) →
        (∀ (x8 x9 : Fin x1), x2.Adj x8 x9 → x8 ∉ x4) →
        (∃ (x9 : Fin x1) (x10 : Fin x1), x2.Adj x9 x10) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →
        (∃ g ∈ x5.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
        x1 ≤ x5.output ∧ x5.output + (1 : ℕ) = x1 + x5.size →
        PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →
        (∀ x12 ∉ x4,
          have x14 : List PEqualNP.CircuitLowerBounds.Gate := List.filter (fun (x14 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x14.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x14.inputs).contains ↑x12) x5.gates;
          x14.length ≤ (3 : ℕ) ∧ (x14.length = (3 : ℕ) → ∀ x16 ∈ x14, x16.op = PEqualNP.CircuitLowerBounds.GateOp.or)) →
        ∀ (x13 x14 : Fin x1),
          x2.Adj x13 x14 →
          (List.filter (fun (x15 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x15.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x15.inputs).contains ↑x13) x5.gates).length ≤ (2 : ℕ) →
          (List.filter (fun (x15 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x15.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x15.inputs).contains ↑x14) x5.gates).length ≤ (2 : ℕ) →
          ∃ x14 ∉ x4, ∃ (x15 : ℕ), x15 + (4 : ℕ) ≤ x5.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x16 : Fin x1 → Bool) => PEqualNP.MetaComplexity.circuitFun x1 x5 (Function.update x16 x14 Bool.false)) x15) :
    ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),   (∀ x6 ∉ x4, (x2.neighborSet x6).ncard = (3 : ℕ)) →     (∀ (x7 : Fin x1) (x8 : x2.Walk x7 x7), x8.IsCycle → (7 : ℕ) ≤ x8.length) →       (∀ (x8 x9 : Fin x1), x2.Adj x8 x9 → x8 ∉ x4) →         (∃ (x9 : Fin x1) (x10 : Fin x1), x2.Adj x9 x10) →           PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →             PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →               (∀ x12 ∉ x4,                   have x14 : List PEqualNP.CircuitLowerBounds.Gate := List.filter (fun (x14 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x14.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x14.inputs).contains ↑x12) x5.gates;                   x14.length ≤ (3 : ℕ) ∧ (x14.length = (3 : ℕ) → ∀ x16 ∈ x14, x16.op = PEqualNP.CircuitLowerBounds.GateOp.or)) →                 (∃ (x13 : Fin x1) (x14 : Fin x1), x2.Adj x13 x14 ∧ (List.filter (fun (x15 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x15.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x15.inputs).contains ↑x13) x5.gates).length ≤ (2 : ℕ) ∧ (List.filter (fun (x15 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x15.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x15.inputs).contains ↑x14) x5.gates).length ≤ (2 : ℕ)) → ∃ x14 ∉ x4, ∃ (x15 : ℕ), x15 + (4 : ℕ) ≤ x5.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x16 : Fin x1 → Bool) => PEqualNP.MetaComplexity.circuitFun x1 x5 (Function.update x16 x14 Bool.false)) x15 := by
  intro x1 x2 x3 x4 C hDeg hGirth hNoIn4 hEdge hMin hFun hFanout hPair
  rcases hEdge with ⟨u0, v0, huv0⟩
  rcases hPair with ⟨p13, p14, hAdj1314, hF13, hF14⟩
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
  have hEvalGraph : ∀ (f : Fin x1 → Bool),
      C.eval (List.ofFn f) = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 f := fun f => congrFun hFun f
  have hTrue : C.eval (List.ofFn (fun (_ : Fin x1) => true)) = true := by
    rw [hEvalGraph (fun _ => true)]
    change (decide (∃ a ∈ x4, true = true) ||
      decide (∃ u v : Fin x1, x2.Adj u v ∧ true = true ∧ true = true)) = true
    have h2 : decide (∃ u v : Fin x1, x2.Adj u v ∧ true = true ∧ true = true) = true :=
      decide_eq_true ⟨u0, v0, huv0, rfl, rfl⟩
    rw [h2, Bool.or_true]
  have hOutLt : C.output < x1 + C.size := by
    by_contra hge
    have hge : x1 + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn (fun (_ : Fin x1) => true))).getD C.output false = true := hTrue
    have hl : (C.gates.foldl step (List.ofFn (fun (_ : Fin x1) => true))).length = x1 + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn (fun (_ : Fin x1) => true))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : x1 ≤ C.output := by
    by_contra hlt
    have hlt : C.output < x1 := Nat.lt_of_not_ge hlt
    let w0 : Fin x1 := ⟨C.output, hlt⟩
    by_cases hw4 : w0 ∈ x4
    · let fE : Fin x1 → Bool := fun i => decide (i = u0 ∨ i = v0)
      have hGraphT : PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 fE = true := by
        change (decide (∃ a ∈ x4, fE a = true) || decide (∃ u v, x2.Adj u v ∧ fE u = true ∧ fE v = true)) = true
        have h2 : decide (∃ u v, x2.Adj u v ∧ fE u = true ∧ fE v = true) = true :=
          decide_eq_true ⟨u0, v0, huv0, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩
        rw [h2, Bool.or_true]
      have hev : (C.gates.foldl step (List.ofFn fE)).getD C.output false = true := by
        change C.eval (List.ofFn fE) = true
        rw [hEvalGraph fE, hGraphT]
      rw [hPref C.gates (List.ofFn fE) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = u0 ∨ w0 = v0) = true at hev
      rcases of_decide_eq_true hev with hwu | hwv
      · rw [hwu] at hw4
        exact hNoIn4 u0 v0 huv0 hw4
      · rw [hwv] at hw4
        exact hNoIn4 v0 u0 huv0.symm hw4
    · let fS : Fin x1 → Bool := fun i => decide (i = w0)
      have hGraphF : PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 fS = false := by
        change (decide (∃ a ∈ x4, fS a = true) || decide (∃ u v, x2.Adj u v ∧ fS u = true ∧ fS v = true)) = false
        refine Bool.or_eq_false_iff.mpr ⟨decide_eq_false ?_, decide_eq_false ?_⟩
        · rintro ⟨a, ha, hfa⟩
          have haw : a = w0 := of_decide_eq_true hfa
          rw [haw] at ha
          exact hw4 ha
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
  let k : ℕ := C.output - x1 + (1 : ℕ)
  have hkLe : k ≤ C.gates.length := by
    change C.output < x1 + C.gates.length at hOutLt
    dsimp only [k]
    omega
  let C' : PEqualNP.CircuitLowerBounds.Circuit := { gates := C.gates.take k, output := C.output }
  have hC'Len : C'.gates.length = k := by
    change (C.gates.take k).length = k
    rw [List.length_take]
    exact Nat.min_eq_left hkLe
  have hC'Fan : PEqualNP.MetaComplexity.FanInTwo C' :=
    fun g hg => hMin.1 g (List.mem_of_mem_take hg)
  have hC'Fun : PEqualNP.MetaComplexity.circuitFun x1 C' = PEqualNP.MetaComplexity.circuitFun x1 C := by
    funext f
    change ((C.gates.take k).foldl step (List.ofFn f)).getD C.output false =
      (C.gates.foldl step (List.ofFn f)).getD C.output false
    have hl : ((C.gates.take k).foldl step (List.ofFn f)).length = x1 + k := by
      rw [hLen, List.length_ofFn, List.length_take, Nat.min_eq_left hkLe]
    have hR : C.gates.foldl step (List.ofFn f) =
        (C.gates.drop k).foldl step ((C.gates.take k).foldl step (List.ofFn f)) := by
      rw [← List.foldl_append, List.take_append_drop]
    rw [hR]
    exact (hPref (C.gates.drop k) ((C.gates.take k).foldl step (List.ofFn f)) C.output (by rw [hl]; dsimp only [k]; omega)).symm
  have hSizeLe : C.size ≤ C'.size := hMin.2 C' hC'Fan hC'Fun
  have hOutEq : C.output + (1 : ℕ) = x1 + C.size := by
    change C.gates.length ≤ C'.gates.length at hSizeLe
    rw [hC'Len] at hSizeLe
    change C.output + (1 : ℕ) = x1 + C.gates.length
    dsimp only [k] at hSizeLe hkLe
    omega
  rcases Classical.em (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) with hNot | hNoNot
  · exact @hHasNot x1 x2 x3 x4 C hDeg hGirth hNoIn4 ⟨u0, v0, huv0⟩ hMin hNot ⟨hOutGe, hOutEq⟩ hFun hFanout p13 p14 hAdj1314 hF13 hF14
  · have hMonoC : PEqualNP.MetaComplexity.Monotone2 C := by
      intro g hg
      refine ⟨?_, (hMin.1 g hg).2⟩
      rcases (hMin.1 g hg).1 with hAnd | hOr | hNotOp
      · exact Or.inl hAnd
      · exact Or.inr hOr
      · exact False.elim (hNoNot ⟨g, hg, hNotOp⟩)
    exact @hMono x1 x2 x3 x4 C hDeg hGirth hNoIn4 ⟨u0, v0, huv0⟩ hMin hMonoC ⟨hOutGe, hOutEq⟩ hFun hFanout p13 p14 hAdj1314 hF13 hF14
