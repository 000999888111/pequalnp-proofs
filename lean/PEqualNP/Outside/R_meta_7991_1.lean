import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Girth

theorem PEqualNP.Outside.R_meta_7991_1
    (hMonoCase :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),
        ¬x2.Colorable (2 : ℕ) →
        (∀ x7 ∉ x4, (x2.neighborSet x7).ncard = (3 : ℕ)) →
        (7 : ℕ∞) ≤ x2.egirth →
        (∀ (x9 x10 : Fin x1), x2.Adj x9 x10 → x9 ∉ x4) →
        (∃ (x10 : Fin x1) (x11 : Fin x1), x2.Adj x10 x11) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →
        PEqualNP.MetaComplexity.Monotone2 x5 →
        x1 ≤ x5.output ∧ x5.output < x1 + x5.size →
        PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →
        ∃ (x13 : Fin x1) (x14 : Fin x1) (x15 : PEqualNP.CircuitLowerBounds.Circuit) (x16 : ℕ → ℕ) (x17 : ℕ → ℕ),
          x2.Adj x13 x14 ∧ PEqualNP.MetaComplexity.FanInTwo x15 ∧ x15.size ≤ x5.size ∧ PEqualNP.MetaComplexity.circuitFun x1 x15 = PEqualNP.MetaComplexity.circuitFun x1 x5 ∧
          ∀ x18 < (7 : ℕ), x16 x18 < x15.size ∧ x17 x18 < x1 + x16 x18 ∧ (∀ x20 < x18, x16 x18 < x16 x20) ∧
            ((∀ (x20 : Fin x1 → Bool), have x21 : List Bool := x15.wires (List.ofFn (Function.update (Function.update x20 x13 Bool.false) x14 Bool.false)); x21.getD (x1 + x16 x18) Bool.false = x21.getD (x17 x18) Bool.false) ∨
              x15.output ≠ x1 + x16 x18 ∧ (∀ x20 < x18, x17 x20 ≠ x1 + x16 x18) ∧ ∀ (x20 : ℕ) (x21 : PEqualNP.CircuitLowerBounds.Gate), x16 x18 < x20 → x15.gates[x20]? = Option.some x21 → x1 + x16 x18 ∈ x21.inputs → ∃ x25 < x18, x16 x25 = x20))
    (hNotCase :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),
        ¬x2.Colorable (2 : ℕ) →
        (∀ x7 ∉ x4, (x2.neighborSet x7).ncard = (3 : ℕ)) →
        (7 : ℕ∞) ≤ x2.egirth →
        (∀ (x9 x10 : Fin x1), x2.Adj x9 x10 → x9 ∉ x4) →
        (∃ (x10 : Fin x1) (x11 : Fin x1), x2.Adj x10 x11) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →
        (∃ g ∈ x5.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
        x1 ≤ x5.output ∧ x5.output < x1 + x5.size →
        PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →
        ∃ (x13 : Fin x1) (x14 : Fin x1) (x15 : PEqualNP.CircuitLowerBounds.Circuit) (x16 : ℕ → ℕ) (x17 : ℕ → ℕ),
          x2.Adj x13 x14 ∧ PEqualNP.MetaComplexity.FanInTwo x15 ∧ x15.size ≤ x5.size ∧ PEqualNP.MetaComplexity.circuitFun x1 x15 = PEqualNP.MetaComplexity.circuitFun x1 x5 ∧
          ∀ x18 < (7 : ℕ), x16 x18 < x15.size ∧ x17 x18 < x1 + x16 x18 ∧ (∀ x20 < x18, x16 x18 < x16 x20) ∧
            ((∀ (x20 : Fin x1 → Bool), have x21 : List Bool := x15.wires (List.ofFn (Function.update (Function.update x20 x13 Bool.false) x14 Bool.false)); x21.getD (x1 + x16 x18) Bool.false = x21.getD (x17 x18) Bool.false) ∨
              x15.output ≠ x1 + x16 x18 ∧ (∀ x20 < x18, x17 x20 ≠ x1 + x16 x18) ∧ ∀ (x20 : ℕ) (x21 : PEqualNP.CircuitLowerBounds.Gate), x16 x18 < x20 → x15.gates[x20]? = Option.some x21 → x1 + x16 x18 ∈ x21.inputs → ∃ x25 < x18, x16 x25 = x20)) :
    ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),   ¬x2.Colorable (2 : ℕ) →     (∀ x7 ∉ x4, (x2.neighborSet x7).ncard = (3 : ℕ)) →       (7 : ℕ∞) ≤ x2.egirth →         (∀ (x9 x10 : Fin x1), x2.Adj x9 x10 → x9 ∉ x4) →           (∃ (x10 : Fin x1) (x11 : Fin x1), x2.Adj x10 x11) →             PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →               PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →                 ∃ (x13 : Fin x1) (x14 : Fin x1) (x15 : PEqualNP.CircuitLowerBounds.Circuit) (x16 : ℕ → ℕ) (x17 : ℕ → ℕ),                   x2.Adj x13 x14 ∧                     PEqualNP.MetaComplexity.FanInTwo x15 ∧                       x15.size ≤ x5.size ∧                         PEqualNP.MetaComplexity.circuitFun x1 x15 = PEqualNP.MetaComplexity.circuitFun x1 x5 ∧                           ∀ x18 < (7 : ℕ),                             x16 x18 < x15.size ∧                               x17 x18 < x1 + x16 x18 ∧                                 (∀ x20 < x18, x16 x18 < x16 x20) ∧                                   ((∀ (x20 : Fin x1 → Bool),                                       have x21 : List Bool := x15.wires (List.ofFn (Function.update (Function.update x20 x13 Bool.false) x14 Bool.false));                                       x21.getD (x1 + x16 x18) Bool.false = x21.getD (x17 x18) Bool.false) ∨                                     x15.output ≠ x1 + x16 x18 ∧ (∀ x20 < x18, x17 x20 ≠ x1 + x16 x18) ∧ ∀ (x20 : ℕ) (x21 : PEqualNP.CircuitLowerBounds.Gate), x16 x18 < x20 → x15.gates[x20]? = Option.some x21 → x1 + x16 x18 ∈ x21.inputs → ∃ x25 < x18, x16 x25 = x20) := by
  intro x1 x2 x3 x4 x5 hnc hdeg hgirth hnoAdj hedge hmin heq
  rcases hedge with ⟨u0, v0, hadj0⟩
  have hu0 : u0 ∉ x4 := hnoAdj u0 v0 hadj0
  have hv0 : v0 ∉ x4 := hnoAdj v0 u0 hadj0.symm
  have heval : ∀ (f : Fin x1 → Bool), x5.eval (List.ofFn f) = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 f :=
    fun f => congrFun heq f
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
  let fUV : Fin x1 → Bool := fun i => decide (i = u0 ∨ i = v0)
  have hfUV : x5.eval (List.ofFn fUV) = true := by
    rw [heval fUV]
    change (decide (∃ a ∈ x4, fUV a = true) ||
      decide (∃ u v : Fin x1, x2.Adj u v ∧ fUV u = true ∧ fUV v = true)) = true
    have h2 : decide (∃ u v : Fin x1, x2.Adj u v ∧ fUV u = true ∧ fUV v = true) = true :=
      decide_eq_true ⟨u0, v0, hadj0, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩
    rw [h2, Bool.or_true]
  have hOutLt : x5.output < x1 + x5.size := by
    by_contra hge
    have hge : x1 + x5.size ≤ x5.output := Nat.le_of_not_lt hge
    have hev : (x5.gates.foldl step (List.ofFn fUV)).getD x5.output false = true := hfUV
    have hl : (x5.gates.foldl step (List.ofFn fUV)).length = x1 + x5.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (x5.gates.foldl step (List.ofFn fUV)).getD x5.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : x1 ≤ x5.output := by
    by_contra hlt
    have hlt : x5.output < x1 := Nat.lt_of_not_ge hlt
    let w0 : Fin x1 := ⟨x5.output, hlt⟩
    rcases Classical.em (w0 ∈ x4) with hwIn | hwOut
    · have hev : (x5.gates.foldl step (List.ofFn fUV)).getD x5.output false = true := hfUV
      rw [hPref x5.gates (List.ofFn fUV) x5.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      have hwf : fUV w0 = false := decide_eq_false (by
        rintro (h1 | h2)
        · rw [h1] at hwIn; exact hu0 hwIn
        · rw [h2] at hwIn; exact hv0 hwIn)
      rw [hwf] at hev
      exact Bool.noConfusion hev
    · let fS : Fin x1 → Bool := fun i => decide (i = w0)
      have hCfS : x5.eval (List.ofFn fS) = false := by
        rw [heval fS]
        change (decide (∃ a ∈ x4, fS a = true) ||
          decide (∃ u v : Fin x1, x2.Adj u v ∧ fS u = true ∧ fS v = true)) = false
        have h1 : decide (∃ a ∈ x4, fS a = true) = false :=
          decide_eq_false (by
            rintro ⟨a, ha, hfa⟩
            have haw : a = w0 := of_decide_eq_true hfa
            rw [haw] at ha
            exact hwOut ha)
        have h2 : decide (∃ u v : Fin x1, x2.Adj u v ∧ fS u = true ∧ fS v = true) = false :=
          decide_eq_false (by
            rintro ⟨p, q, hpq, hp, hq⟩
            have hpw : p = w0 := of_decide_eq_true hp
            have hqw : q = w0 := of_decide_eq_true hq
            rw [hpw, hqw] at hpq
            exact x2.ne_of_adj hpq rfl)
        rw [h1, h2]
        rfl
      have hev : (x5.gates.foldl step (List.ofFn fS)).getD x5.output false = false := hCfS
      rw [hPref x5.gates (List.ofFn fS) x5.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = w0) = false at hev
      rw [decide_eq_true rfl] at hev
      exact Bool.noConfusion hev
  rcases Classical.em (∃ g ∈ x5.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) with hNot | hNoNot
  · exact @hNotCase x1 x2 x3 x4 x5 hnc hdeg hgirth hnoAdj ⟨u0, v0, hadj0⟩ hmin hNot ⟨hOutGe, hOutLt⟩ heq
  · have hMono : PEqualNP.MetaComplexity.Monotone2 x5 := by
      intro g hg
      refine ⟨?_, (hmin.1 g hg).2⟩
      rcases (hmin.1 g hg).1 with hAnd | hOr | hNotOp
      · exact Or.inl hAnd
      · exact Or.inr hOr
      · exact False.elim (hNoNot ⟨g, hg, hNotOp⟩)
    exact @hMonoCase x1 x2 x3 x4 x5 hnc hdeg hgirth hnoAdj ⟨u0, v0, hadj0⟩ hmin hMono ⟨hOutGe, hOutLt⟩ heq
