import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.MetaComplexity.CoverPromise

/-- The incidence and cover bookkeeping follows `R_meta_2084_1`.
The AND/NOT reader removal is charged against the three incidences and any lost cover point. -/
theorem PEqualNP.Outside.R_meta_8259_965
    (drop : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (A : Finset (Fin n)) (C : Circuit) (v : Fin n) (g : Gate) (pre post : List Gate),
      (∀ u ∉ A, (G.neighborSet u).ncard = 3) →
      (∀ i j, G.Adj i j → i ∉ A) → v ∉ A →
      IsMinimalCircuit n C → circuitFun n C = graphFun G A →
      C.gates = pre ++ g :: post →
      (g.inputs.take (bif g.op.eval [false] then 1 else 2)).contains v.val → g.op ≠ .or →
      ∃ t, HasCircuitSize n (fun x => graphFun G A (Function.update x v false)) t ∧
        t + 1 + (post.filter fun q =>
          (q.inputs.take (bif q.op.eval [false] then 1 else 2)).contains (n + pre.length)).length ≤ C.size)
    (afterDrop : ∀ (n k s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (A : Finset (Fin n)) (v : Fin n),
      (∀ u ∉ A, (G.neighborSet u).ncard = 3) →
      (∀ u (p : G.Walk u u), p.IsCycle → 7 ≤ p.length) →
      (∀ i j, G.Adj i j → i ∉ A) → v ∉ A →
      (∀ T : Finset (Fin n), IsVertexCover (G.deleteEdges (G.incidenceSet v)) T → k ≤ T.card) →
      HasCircuitSize n (fun x => graphFun G A (Function.update x v false)) s →
      A.card + (G.deleteEdges (G.incidenceSet v)).edgeSet.ncard + k ≤ s + 1)
    (few : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (A : Finset (Fin n)) (C : Circuit) (v : Fin n) (g : Gate) (pre post : List Gate),
      (∀ u ∉ A, (G.neighborSet u).ncard = 3) →
      (∀ u (p : G.Walk u u), p.IsCycle → 7 ≤ p.length) →
      (∀ i j, G.Adj i j → i ∉ A) → v ∉ A →
      (∀ T : Finset (Fin n), IsVertexCover G T → k ≤ T.card) →
      IsMinimalCircuit n C → circuitFun n C = graphFun G A →
      C.gates = pre ++ g :: post →
      (C.gates.filter fun q => (q.inputs.take (bif q.op.eval [false] then 1 else 2)).contains v.val) = [g] →
      g.op ≠ .or →
      let r := (post.filter fun q =>
        (q.inputs.take (bif q.op.eval [false] then 1 else 2)).contains (n + pre.length)).length
      r ≤ 2 → (2 ≤ r → ∃ T : Finset (Fin n),
        IsVertexCover (G.deleteEdges (G.incidenceSet v)) T ∧ T.card < k) →
      A.card + G.edgeSet.ncard + k ≤ C.size + 1)
    (disj : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (A : Finset (Fin n)) (C : Circuit) (v : Fin n) (g : Gate),
      (∀ u ∉ A, (G.neighborSet u).ncard = 3) →
      (∀ u (p : G.Walk u u), p.IsCycle → 7 ≤ p.length) →
      (∀ i j, G.Adj i j → i ∉ A) → v ∉ A →
      (∀ T : Finset (Fin n), IsVertexCover G T → k ≤ T.card) →
      IsMinimalCircuit n C → circuitFun n C = graphFun G A →
      (C.gates.filter fun q => (q.inputs.take (bif q.op.eval [false] then 1 else 2)).contains v.val) = [g] →
      g.op = .or → A.card + G.edgeSet.ncard + k ≤ C.size + 1) :
  (
∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) (x4 : Finset (Fin x1)) (x5 : (Fin x1 → Bool) → Bool) (x6 : PEqualNP.CircuitLowerBounds.Circuit), (∀ x7 ∉ x4, (x3.neighborSet x7).ncard = (3 : ℕ)) → (∀ (x8 : Fin x1) (x9 : x3.Walk x8 x8), x9.IsCycle → (7 : ℕ) ≤ x9.length) → (∀ (x9 x10 : Fin x1), x3.Adj x9 x10 → x9 ∉ x4) → (∃ (x10 : Fin x1) (x11 : Fin x1), x3.Adj x10 x11) → (∀ (x11 : Finset (Fin x1)), (∀ (x12 x13 : Fin x1), x3.Adj x12 x13 → x12 ∈ x11 ∨ x13 ∈ x11) → x2 ≤ x11.card) → (∀ (x12 : Fin x1 → Bool), x5 x12 = Bool.true ↔ (∃ x13 ∈ x4, x12 x13 = Bool.true) ∨ ∃ (x13 : Fin x1) (x14 : Fin x1), x3.Adj x13 x14 ∧ x12 x13 = Bool.true ∧ x12 x14 = Bool.true) → PEqualNP.MetaComplexity.FanInTwo x6 → PEqualNP.MetaComplexity.circuitFun x1 x6 = x5 → (∀ (x15 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 x5 x15 → x6.size ≤ x15) → (∃ x16 ∉ x4, (List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x17.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x17.inputs).contains ↑x16) x6.gates).length = (1 : ℕ) ∧ ∀ x17 ∈ x6.gates, ∀ (x19 : Fin x1), x19 ≠ x16 → x17.inputs = [↑x16, ↑x19] ∨ x17.inputs = [↑x19, ↑x16] → x17.op ≠ PEqualNP.CircuitLowerBounds.GateOp.and ∧ (x17.op = PEqualNP.CircuitLowerBounds.GateOp.or → x19 ∈ x4)) → x4.card + x3.edgeSet.ncard + x2 ≤ x6.size + (1 : ℕ)
  ) := by
  classical
  intro n k G A f C cubic girth apart edge cover spec fan comp least witness
  obtain ⟨v, hv, one, _⟩ := witness
  obtain ⟨g, sole⟩ := List.length_eq_one_iff.mp one
  have graph : f = graphFun G A := by
    funext x
    apply Bool.eq_iff_iff.mpr
    change f x = true ↔
      (decide (∃ a ∈ A, x a = true) || decide (∃ i j, G.Adj i j ∧ x i = true ∧ x j = true)) = true
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using spec x
  have minimal : IsMinimalCircuit n C := by
    refine ⟨fan, fun D ok eq => least D.size ⟨D, ok, le_rfl, ?_⟩⟩
    exact congrFun (eq.trans comp)
  have correct := comp.trans graph
  by_cases hor : g.op = .or
  · exact disj n k G A C v g cubic girth apart hv cover minimal correct sole hor
  have filterMem : g ∈ C.gates.filter (fun q =>
      (q.inputs.take (bif q.op.eval [false] then 1 else 2)).contains v.val) := by rw [sole]; simp
  obtain ⟨gm, gr⟩ := List.mem_filter.mp filterMem
  obtain ⟨pre, post, split⟩ := List.mem_iff_append.mp gm
  let readers := (post.filter fun q =>
    (q.inputs.take (bif q.op.eval [false] then 1 else 2)).contains (n + pre.length)).length
  by_cases small : readers ≤ 1
  · exact few n k G A C v g pre post cubic girth apart hv cover minimal correct split sole hor
      (by change readers ≤ 2; omega) (fun two => by change 2 ≤ readers at two; omega)
  have weakened (T : Finset (Fin n)) (hT : IsVertexCover (G.deleteEdges (G.incidenceSet v)) T) :
      k - 1 ≤ T.card := by
    have lifted : IsVertexCover G (insert v T) := by
      intro i j ij
      by_cases iv : i = v
      · exact Or.inl (iv ▸ Finset.mem_insert_self v T)
      by_cases jv : j = v
      · exact Or.inr (jv ▸ Finset.mem_insert_self v T)
      rcases hT i j (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨ij, iv, jv⟩) with hi | hj
      · exact Or.inl (Finset.mem_insert_of_mem hi)
      · exact Or.inr (Finset.mem_insert_of_mem hj)
    have h := cover (insert v T) lifted
    have card := Finset.card_insert_le v T
    omega
  have inc : (G.incidenceSet v).ncard = 3 := by
    rw [← SimpleGraph.coe_incidenceFinset, Set.ncard_coe_finset,
      SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.ncard_neighborSet, cubic v hv]
  have edges : G.edgeSet.ncard = (G.deleteEdges (G.incidenceSet v)).edgeSet.ncard + 3 := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    have sum := Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.incidenceSet_subset G v) (Set.toFinite _)
    omega
  obtain ⟨t, ht, budget⟩ := drop n G A C v g pre post cubic apart hv minimal correct split gr hor
  change t + 1 + readers ≤ C.size at budget
  by_cases sameCover : ∀ T : Finset (Fin n), IsVertexCover (G.deleteEdges (G.incidenceSet v)) T → k ≤ T.card
  · have residual := afterDrop n k t G A v cubic girth apart hv sameCover ht
    omega
  · by_cases high : 3 ≤ readers
    · have residual := afterDrop n (k - 1) t G A v cubic girth apart hv weakened ht
      omega
    · refine few n k G A C v g pre post cubic girth apart hv cover minimal correct split sole hor
        (by change readers ≤ 2; omega) (fun _ => ?_)
      push Not at sameCover
      exact sameCover
