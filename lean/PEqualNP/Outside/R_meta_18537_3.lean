import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

theorem PEqualNP.Outside.R_meta_18537_3
    (hMonoCase :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj],
        (∀ (x4 : Fin x1), (x2.neighborSet x4).ncard = (0 : ℕ) ∨ (x2.neighborSet x4).ncard = (3 : ℕ)) →
        (∀ (x5 : Fin x1) (x6 : x2.Walk x5 x5), x6.IsCycle → (7 : ℕ) ≤ x6.length) →
        (∃ (x6 : Fin x1) (x7 : Fin x1), x2.Adj x6 x7) →
        (∀ (x7 x8 : Fin x1), (∃ (x9 : Fin x1), x2.Adj x7 x9) → (∃ (x10 : Fin x1), x2.Adj x8 x10) → x2.Reachable x7 x8) →
        ∀ (x8 : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
          PEqualNP.MetaComplexity.Monotone2 C →
          C.size ≤ x8 →
          PEqualNP.MetaComplexity.circuitFun x1 C = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ →
          x1 ≤ C.output ∧ C.output < x1 + C.size →
          PEqualNP.BicliqueBlockCost.HasBlockCost x2 x8)
    (hNotCase :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj],
        (∀ (x4 : Fin x1), (x2.neighborSet x4).ncard = (0 : ℕ) ∨ (x2.neighborSet x4).ncard = (3 : ℕ)) →
        (∀ (x5 : Fin x1) (x6 : x2.Walk x5 x5), x6.IsCycle → (7 : ℕ) ≤ x6.length) →
        (∃ (x6 : Fin x1) (x7 : Fin x1), x2.Adj x6 x7) →
        (∀ (x7 x8 : Fin x1), (∃ (x9 : Fin x1), x2.Adj x7 x9) → (∃ (x10 : Fin x1), x2.Adj x8 x10) → x2.Reachable x7 x8) →
        ∀ (x8 : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
          PEqualNP.MetaComplexity.FanInTwo C →
          (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
          C.size ≤ x8 →
          PEqualNP.MetaComplexity.circuitFun x1 C = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ →
          x1 ≤ C.output ∧ C.output < x1 + C.size →
          PEqualNP.BicliqueBlockCost.HasBlockCost x2 x8) :
    ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj], (∀ (x4 : Fin x1), (x2.neighborSet x4).ncard = (0 : ℕ) ∨ (x2.neighborSet x4).ncard = (3 : ℕ)) → (∀ (x5 : Fin x1) (x6 : x2.Walk x5 x5), x6.IsCycle → (7 : ℕ) ≤ x6.length) → (∃ (x6 : Fin x1) (x7 : Fin x1), x2.Adj x6 x7) → (∀ (x7 x8 : Fin x1), (∃ (x9 : Fin x1), x2.Adj x7 x9) → (∃ (x10 : Fin x1), x2.Adj x8 x10) → x2.Reachable x7 x8) → ∀ (x8 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 (PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅) x8 → PEqualNP.BicliqueBlockCost.HasBlockCost x2 x8 := by
  intro x1 x2 x3 hdeg hgirth hedge hconn x8 hhas
  rcases hhas with ⟨C, hfan, hsz, heval⟩
  have hFunEq : PEqualNP.MetaComplexity.circuitFun x1 C = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ :=
    funext heval
  rcases hedge with ⟨u0, v0, hadj0⟩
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
  have hTrue : C.eval (List.ofFn (fun (_ : Fin x1) => true)) = true := by
    rw [heval (fun _ => true)]
    change (decide (∃ a ∈ (∅ : Finset (Fin x1)), true = true) ||
      decide (∃ u v : Fin x1, x2.Adj u v ∧ true = true ∧ true = true)) = true
    have h2 : decide (∃ u v : Fin x1, x2.Adj u v ∧ true = true ∧ true = true) = true :=
      decide_eq_true ⟨u0, v0, hadj0, rfl, rfl⟩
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
    let fS : Fin x1 → Bool := fun i => decide (i = w0)
    have hCfS : C.eval (List.ofFn fS) = false := by
      rw [heval fS]
      change (decide (∃ a ∈ (∅ : Finset (Fin x1)), fS a = true) ||
        decide (∃ u v : Fin x1, x2.Adj u v ∧ fS u = true ∧ fS v = true)) = false
      have h1 : decide (∃ a ∈ (∅ : Finset (Fin x1)), fS a = true) = false :=
        decide_eq_false (by rintro ⟨a, ha, _⟩; exact Finset.notMem_empty a ha)
      have h2 : decide (∃ u v : Fin x1, x2.Adj u v ∧ fS u = true ∧ fS v = true) = false :=
        decide_eq_false (by
          rintro ⟨p, q, hpq, hp, hq⟩
          have hpw : p = w0 := of_decide_eq_true hp
          have hqw : q = w0 := of_decide_eq_true hq
          rw [hpw, hqw] at hpq
          exact x2.loopless.irrefl w0 hpq)
      rw [h1, h2]
      rfl
    have hev : (C.gates.foldl step (List.ofFn fS)).getD C.output false = false := hCfS
    rw [hPref C.gates (List.ofFn fS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  rcases Classical.em (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) with hNot | hNoNot
  · exact @hNotCase x1 x2 x3 hdeg hgirth ⟨u0, v0, hadj0⟩ hconn x8 C hfan hNot hsz hFunEq ⟨hOutGe, hOutLt⟩
  · have hMono : PEqualNP.MetaComplexity.Monotone2 C := by
      intro g hg
      refine ⟨?_, (hfan g hg).2⟩
      rcases (hfan g hg).1 with hAnd | hOr | hNotOp
      · exact Or.inl hAnd
      · exact Or.inr hOr
      · exact False.elim (hNoNot ⟨g, hg, hNotOp⟩)
    exact @hMonoCase x1 x2 x3 hdeg hgirth ⟨u0, v0, hadj0⟩ hconn x8 C hMono hsz hFunEq ⟨hOutGe, hOutLt⟩
