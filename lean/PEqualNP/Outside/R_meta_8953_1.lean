import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8953_1
    (hMono :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),
        ¬x2.Colorable (2 : ℕ) →
        (∀ x7 ∉ x4, (x2.neighborSet x7).ncard = (3 : ℕ)) →
        (∀ (x8 : Fin x1) (x9 : x2.Walk x8 x8), x9.IsCycle → (7 : ℕ) ≤ x9.length) →
        (∀ (x9 x10 : Fin x1), x2.Adj x9 x10 → x9 ∉ x4) →
        (∃ (x10 : Fin x1) (x11 : Fin x1), x2.Adj x10 x11) →
        PEqualNP.MetaComplexity.Monotone2 x5 →
        x1 ≤ x5.output ∧ x5.output < x1 + x5.size →
        (∀ (x12 : Fin x1 → Bool), x5.eval (List.ofFn x12) = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 x12) →
        (∀ (x13 : Finset (Fin x1)), (∀ (x14 x15 : Fin x1), x2.Adj x14 x15 → x14 ∈ x13 ∨ x15 ∈ x13) → x5.size + (1 : ℕ) < x4.card + x2.edgeSet.ncard + x13.card) →
        (∀ (x14 x15 : Fin x1), x2.Adj x14 x15 → ∀ (x17 : Finset ℕ), (∀ x18 ∈ x17, x18 < x5.size) → (∀ x19 ∈ x17, ∃ (x21 : ℕ), (x21 < x1 + x19 ∨ x1 + x5.size ≤ x21) ∧ ∀ (x22 : Fin x1 → Bool), have x23 : List Bool := x5.wires (List.ofFn (Function.update (Function.update x22 x14 Bool.false) x15 Bool.false)); x23.getD (x1 + x19) Bool.false = x23.getD x21 Bool.false) → x17.card < (7 : ℕ)) →
        ∃ (x15 : Fin x1) (x16 : Fin x1), x2.Adj x15 x16 ∧ ∃ (x17 : ℕ), x17 + (7 : ℕ) ≤ x5.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x18 : Fin x1 → Bool) => PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 (Function.update (Function.update x18 x15 Bool.false) x16 Bool.false)) x17)
    (hHasNot :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),
        ¬x2.Colorable (2 : ℕ) →
        (∀ x7 ∉ x4, (x2.neighborSet x7).ncard = (3 : ℕ)) →
        (∀ (x8 : Fin x1) (x9 : x2.Walk x8 x8), x9.IsCycle → (7 : ℕ) ≤ x9.length) →
        (∀ (x9 x10 : Fin x1), x2.Adj x9 x10 → x9 ∉ x4) →
        (∃ (x10 : Fin x1) (x11 : Fin x1), x2.Adj x10 x11) →
        PEqualNP.MetaComplexity.FanInTwo x5 →
        (∃ g ∈ x5.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
        x1 ≤ x5.output ∧ x5.output < x1 + x5.size →
        (∀ (x12 : Fin x1 → Bool), x5.eval (List.ofFn x12) = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 x12) →
        (∀ (x13 : Finset (Fin x1)), (∀ (x14 x15 : Fin x1), x2.Adj x14 x15 → x14 ∈ x13 ∨ x15 ∈ x13) → x5.size + (1 : ℕ) < x4.card + x2.edgeSet.ncard + x13.card) →
        (∀ (x14 x15 : Fin x1), x2.Adj x14 x15 → ∀ (x17 : Finset ℕ), (∀ x18 ∈ x17, x18 < x5.size) → (∀ x19 ∈ x17, ∃ (x21 : ℕ), (x21 < x1 + x19 ∨ x1 + x5.size ≤ x21) ∧ ∀ (x22 : Fin x1 → Bool), have x23 : List Bool := x5.wires (List.ofFn (Function.update (Function.update x22 x14 Bool.false) x15 Bool.false)); x23.getD (x1 + x19) Bool.false = x23.getD x21 Bool.false) → x17.card < (7 : ℕ)) →
        ∃ (x15 : Fin x1) (x16 : Fin x1), x2.Adj x15 x16 ∧ ∃ (x17 : ℕ), x17 + (7 : ℕ) ≤ x5.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x18 : Fin x1 → Bool) => PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 (Function.update (Function.update x18 x15 Bool.false) x16 Bool.false)) x17) :
    ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),   ¬x2.Colorable (2 : ℕ) →     (∀ x7 ∉ x4, (x2.neighborSet x7).ncard = (3 : ℕ)) →       (∀ (x8 : Fin x1) (x9 : x2.Walk x8 x8), x9.IsCycle → (7 : ℕ) ≤ x9.length) →         (∀ (x9 x10 : Fin x1), x2.Adj x9 x10 → x9 ∉ x4) →           (∃ (x10 : Fin x1) (x11 : Fin x1), x2.Adj x10 x11) →             PEqualNP.MetaComplexity.FanInTwo x5 →               (∀ (x12 : Fin x1 → Bool), x5.eval (List.ofFn x12) = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 x12) →                 (∀ (x13 : Finset (Fin x1)), (∀ (x14 x15 : Fin x1), x2.Adj x14 x15 → x14 ∈ x13 ∨ x15 ∈ x13) → x5.size + (1 : ℕ) < x4.card + x2.edgeSet.ncard + x13.card) →                   (∀ (x14 x15 : Fin x1),                       x2.Adj x14 x15 →                         ∀ (x17 : Finset ℕ),                           (∀ x18 ∈ x17, x18 < x5.size) →                             (∀ x19 ∈ x17,                                 ∃ (x21 : ℕ),                                   (x21 < x1 + x19 ∨ x1 + x5.size ≤ x21) ∧                                     ∀ (x22 : Fin x1 → Bool),                                       have x23 : List Bool := x5.wires (List.ofFn (Function.update (Function.update x22 x14 Bool.false) x15 Bool.false));                                       x23.getD (x1 + x19) Bool.false = x23.getD x21 Bool.false) →                               x17.card < (7 : ℕ)) →                     ∃ (x15 : Fin x1) (x16 : Fin x1), x2.Adj x15 x16 ∧ ∃ (x17 : ℕ), x17 + (7 : ℕ) ≤ x5.size ∧ PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x18 : Fin x1 → Bool) => PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 (Function.update (Function.update x18 x15 Bool.false) x16 Bool.false)) x17 := by
  intro n G _ A C hNotCol hDeg hGirth hNoA hEdge hFan hEval hVC hNo7
  obtain ⟨u, v, huv⟩ := hEdge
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
  let xuv : Fin n → Bool := fun i => decide (i = u ∨ i = v)
  have hCuv : C.eval (List.ofFn xuv) = true := by
    rw [hEval xuv]
    change (decide (∃ a ∈ A, xuv a = true) || decide (∃ p q, G.Adj p q ∧ xuv p = true ∧ xuv q = true)) = true
    rw [Bool.or_eq_true]
    exact Or.inr (decide_eq_true ⟨u, v, huv, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩)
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
    by_cases hwA : w0 ∈ A
    · have huNotA : u ∉ A := hNoA u v huv
      have hvNotA : v ∉ A := hNoA v u huv.symm
      have hwNeU : w0 ≠ u := fun h => huNotA (h ▸ hwA)
      have hwNeV : w0 ≠ v := fun h => hvNotA (h ▸ hwA)
      have hev : (C.gates.foldl step (List.ofFn xuv)).getD C.output false = true := hCuv
      rw [hPref C.gates (List.ofFn xuv) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = u ∨ w0 = v) = true at hev
      rcases of_decide_eq_true hev with h1 | h2
      · exact hwNeU h1
      · exact hwNeV h2
    · let xS : Fin n → Bool := fun i => decide (i = w0)
      have hCS : C.eval (List.ofFn xS) = false := by
        rw [hEval xS]
        change (decide (∃ a ∈ A, xS a = true) || decide (∃ p q, G.Adj p q ∧ xS p = true ∧ xS q = true)) = false
        rw [Bool.or_eq_false_iff]
        constructor
        · exact decide_eq_false (fun h => by
            rcases h with ⟨a, haA, hxa⟩
            have haw : a = w0 := of_decide_eq_true hxa
            exact hwA (haw ▸ haA))
        · exact decide_eq_false (fun h => by
            rcases h with ⟨p, q, hpq, hxp, hxq⟩
            have hpw : p = w0 := of_decide_eq_true hxp
            have hqw : q = w0 := of_decide_eq_true hxq
            rw [hpw, hqw] at hpq
            exact G.ne_of_adj hpq rfl)
      have hev : (C.gates.foldl step (List.ofFn xS)).getD C.output false = false := hCS
      rw [hPref C.gates (List.ofFn xS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = w0) = false at hev
      rw [decide_eq_true rfl] at hev
      exact Bool.noConfusion hev
  by_cases hNot : ∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · exact hHasNot n G A C hNotCol hDeg hGirth hNoA ⟨u, v, huv⟩ hFan hNot ⟨hOutGe, hOutLt⟩ hEval hVC hNo7
  · have hMono2 : PEqualNP.MetaComplexity.Monotone2 C := by
      intro g hg
      have hf := hFan g hg
      refine ⟨?_, hf.2⟩
      rcases hf.1 with hAnd | hOr | hNg
      · exact Or.inl hAnd
      · exact Or.inr hOr
      · exact False.elim (hNot ⟨g, hg, hNg⟩)
    exact hMono n G A C hNotCol hDeg hGirth hNoA ⟨u, v, huv⟩ hMono2 ⟨hOutGe, hOutLt⟩ hEval hVC hNo7
